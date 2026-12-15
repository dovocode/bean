//! Exact arbitrary-precision signed integer (`BigInt`) and reduced rational (`BigRat`)
//! arithmetic in pure Rust so the SMT simplex engine never suffers arithmetic overflow.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

const BASE: u64 = 1u64 << 32;

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct BigInt {
    neg: bool,
    /// Little-endian base-2^32 limbs, normalized so no trailing zeros exist.
    /// Zero is represented as `neg = false, limbs = []`.
    limbs: Vec<u32>,
}

impl BigInt {
    pub fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    pub fn one() -> Self {
        Self {
            neg: false,
            limbs: vec![1],
        }
    }

    pub fn from_i64(v: i64) -> Self {
        Self::from_i128(v as i128)
    }

    pub fn from_i128(v: i128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag & 0xFFFF_FFFF) as u32);
            mag >>= 32;
        }
        Self { neg, limbs }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_neg(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    pub fn is_pos(&self) -> bool {
        !self.neg && !self.limbs.is_empty()
    }

    pub fn abs(&self) -> Self {
        Self {
            neg: false,
            limbs: self.limbs.clone(),
        }
    }

    pub fn to_i128(&self) -> Option<i128> {
        if self.limbs.len() > 4 {
            return None;
        }
        let mut mag: u128 = 0;
        for &limb in self.limbs.iter().rev() {
            mag = (mag << 32) | (limb as u128);
        }
        if self.neg {
            if mag == (1u128 << 127) {
                Some(i128::MIN)
            } else if mag < (1u128 << 127) {
                Some(-(mag as i128))
            } else {
                None
            }
        } else if mag <= i128::MAX as u128 {
            Some(mag as i128)
        } else {
            None
        }
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        a.len().cmp(&b.len()).then_with(|| {
            for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
                match x.cmp(&y) {
                    Ordering::Equal => continue,
                    ord => return ord,
                }
            }
            Ordering::Equal
        })
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let len = a.len().max(b.len());
        let mut out = Vec::with_capacity(len + 1);
        let mut carry: u64 = 0;
        for i in 0..len {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let sum = av + bv + carry;
            out.push((sum & 0xFFFF_FFFF) as u32);
            carry = sum >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Assumes `a >= b` in magnitude.
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for i in 0..a.len() {
            let av = a[i] as i64;
            let bv = *b.get(i).unwrap_or(&0) as i64;
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u32; a.len() + b.len()];
        for (i, &av) in a.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &bv) in b.iter().enumerate() {
                let prod = (av as u64) * (bv as u64) + (out[i + j] as u64) + carry;
                out[i + j] = (prod & 0xFFFF_FFFF) as u32;
                carry = prod >> 32;
            }
            out[i + b.len()] = carry as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    /// Unsigned magnitude division returning `(quotient, remainder)`.
    fn div_rem_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        assert!(!b.is_empty(), "division by zero");
        match Self::cmp_mag(a, b) {
            Ordering::Less => return (Vec::new(), a.to_vec()),
            Ordering::Equal => return (vec![1], Vec::new()),
            Ordering::Greater => {}
        }
        // Fast path for single-limb divisor
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem: u64 = 0;
            for i in (0..a.len()).rev() {
                let cur = (rem << 32) | (a[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while q.last() == Some(&0) {
                q.pop();
            }
            let r = if rem == 0 {
                Vec::new()
            } else {
                vec![rem as u32]
            };
            return (q, r);
        }

        // Binary long division for multi-limb divisors (simple, exact, bug-free)
        let n_bits = (a.len() - 1) * 32 + (32 - a.last().unwrap().leading_zeros() as usize);
        let mut q = vec![0u32; a.len()];
        let mut rem: Vec<u32> = Vec::new();
        for bit in (0..n_bits).rev() {
            // rem = (rem << 1) | bit_i(a)
            let mut carry = (a[bit / 32] >> (bit % 32)) & 1;
            for limb in &mut rem {
                let next_carry = *limb >> 31;
                *limb = (*limb << 1) | carry;
                carry = next_carry;
            }
            if carry != 0 {
                rem.push(carry);
            }
            if Self::cmp_mag(&rem, b) != Ordering::Less {
                rem = Self::sub_mag(&rem, b);
                q[bit / 32] |= 1u32 << (bit % 32);
            }
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        (q, rem)
    }

    /// Truncating division returning `(quotient, remainder)` with `a == q * b + r`.
    pub fn div_rem(&self, other: &Self) -> (Self, Self) {
        let (q_limbs, r_limbs) = Self::div_rem_mag(&self.limbs, &other.limbs);
        let mut q = Self {
            neg: self.neg ^ other.neg,
            limbs: q_limbs,
        };
        let mut r = Self {
            neg: self.neg,
            limbs: r_limbs,
        };
        q.normalize();
        r.normalize();
        (q, r)
    }

    pub fn gcd(a: &Self, b: &Self) -> Self {
        let mut x = a.abs();
        let mut y = b.abs();
        while !y.is_zero() {
            let (_, r) = x.div_rem(&y);
            x = y;
            y = r;
        }
        x
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_neg(), other.is_neg()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_mag(&self.limbs, &other.limbs),
            (true, true) => Self::cmp_mag(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for &BigInt {
    type Output = BigInt;
    fn neg(self) -> BigInt {
        if self.is_zero() {
            BigInt::zero()
        } else {
            BigInt {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }
}

impl Neg for BigInt {
    type Output = BigInt;
    fn neg(mut self) -> BigInt {
        if !self.is_zero() {
            self.neg = !self.neg;
        }
        self
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, rhs: &BigInt) -> BigInt {
        if self.neg == rhs.neg {
            let mut res = BigInt {
                neg: self.neg,
                limbs: BigInt::add_mag(&self.limbs, &rhs.limbs),
            };
            res.normalize();
            res
        } else {
            match BigInt::cmp_mag(&self.limbs, &rhs.limbs) {
                Ordering::Equal => BigInt::zero(),
                Ordering::Greater => {
                    let mut res = BigInt {
                        neg: self.neg,
                        limbs: BigInt::sub_mag(&self.limbs, &rhs.limbs),
                    };
                    res.normalize();
                    res
                }
                Ordering::Less => {
                    let mut res = BigInt {
                        neg: rhs.neg,
                        limbs: BigInt::sub_mag(&rhs.limbs, &self.limbs),
                    };
                    res.normalize();
                    res
                }
            }
        }
    }
}

impl Sub for &BigInt {
    type Output = BigInt;
    fn sub(self, rhs: &BigInt) -> BigInt {
        self + &(-rhs)
    }
}

impl Mul for &BigInt {
    type Output = BigInt;
    fn mul(self, rhs: &BigInt) -> BigInt {
        let mut res = BigInt {
            neg: self.neg ^ rhs.neg,
            limbs: BigInt::mul_mag(&self.limbs, &rhs.limbs),
        };
        res.normalize();
        res
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        if self.neg {
            write!(f, "-")?;
        }
        let base10 = BigInt::from_i64(1_000_000_000);
        let mut cur = self.abs();
        let mut chunks = Vec::new();
        while !cur.is_zero() {
            let (q, r) = cur.div_rem(&base10);
            chunks.push(r.to_i128().unwrap() as u32);
            cur = q;
        }
        let last = chunks.pop().unwrap();
        write!(f, "{last}")?;
        for chunk in chunks.into_iter().rev() {
            write!(f, "{chunk:09}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// Reduced exact rational number `num / den` with `den > 0`.
#[derive(Clone, Eq, PartialEq)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigInt,
}

impl BigRat {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigInt::one(),
        }
    }

    pub fn from_int(n: BigInt) -> Self {
        Self {
            num: n,
            den: BigInt::one(),
        }
    }

    pub fn from_i64(n: i64) -> Self {
        Self::from_int(BigInt::from_i64(n))
    }

    pub fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "zero denominator");
        if num.is_zero() {
            return Self::zero();
        }
        if den.is_neg() {
            num = -num;
            den = -den;
        }
        let g = BigInt::gcd(&num, &den);
        if g > BigInt::one() {
            let (nq, _) = num.div_rem(&g);
            let (dq, _) = den.div_rem(&g);
            Self { num: nq, den: dq }
        } else {
            Self { num, den }
        }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_pos(&self) -> bool {
        self.num.is_pos()
    }

    pub fn is_neg(&self) -> bool {
        self.num.is_neg()
    }

    pub fn is_integer(&self) -> bool {
        self.den == BigInt::one()
    }

    /// Returns `floor(self)` as an exact `BigInt`.
    pub fn floor(&self) -> BigInt {
        let (q, r) = self.num.div_rem(&self.den);
        if r.is_neg() {
            &q - &BigInt::one()
        } else {
            q
        }
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for &BigRat {
    type Output = BigRat;
    fn neg(self) -> BigRat {
        BigRat {
            num: -&self.num,
            den: self.den.clone(),
        }
    }
}

impl Neg for BigRat {
    type Output = BigRat;
    fn neg(mut self) -> BigRat {
        self.num = -self.num;
        self
    }
}

impl Add for &BigRat {
    type Output = BigRat;
    fn add(self, rhs: &BigRat) -> BigRat {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        if self.den == rhs.den {
            BigRat::new(&self.num + &rhs.num, self.den.clone())
        } else {
            BigRat::new(
                &(&self.num * &rhs.den) + &(&rhs.num * &self.den),
                &self.den * &rhs.den,
            )
        }
    }
}

impl Sub for &BigRat {
    type Output = BigRat;
    fn sub(self, rhs: &BigRat) -> BigRat {
        self + &(-rhs)
    }
}

impl Mul for &BigRat {
    type Output = BigRat;
    fn mul(self, rhs: &BigRat) -> BigRat {
        if self.is_zero() || rhs.is_zero() {
            return BigRat::zero();
        }
        BigRat::new(&self.num * &rhs.num, &self.den * &rhs.den)
    }
}

impl Div for &BigRat {
    type Output = BigRat;
    fn div(self, rhs: &BigRat) -> BigRat {
        assert!(!rhs.is_zero(), "rational division by zero");
        if self.is_zero() {
            return BigRat::zero();
        }
        BigRat::new(&self.num * &rhs.den, &self.den * &rhs.num)
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_integer() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Debug for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bigint_arithmetic_matches_i128() {
        let samples: &[i128] = &[
            0,
            1,
            -1,
            42,
            -42,
            i32::MAX as i128,
            i32::MIN as i128,
            1_000_000_000_000,
            -9_876_543_210_123,
            (1i128 << 65) + 12345,
            -((1i128 << 65) + 98765),
        ];
        for &a in samples {
            let ba = BigInt::from_i128(a);
            assert_eq!(ba.to_i128(), Some(a));
            assert_eq!(ba.to_string(), a.to_string());
            for &b in samples {
                let bb = BigInt::from_i128(b);
                assert_eq!((&ba + &bb).to_i128(), Some(a + b));
                assert_eq!((&ba - &bb).to_i128(), Some(a - b));
                if let Some(p) = a.checked_mul(b) {
                    assert_eq!((&ba * &bb).to_i128(), Some(p));
                }
                if b != 0 {
                    let (q, r) = ba.div_rem(&bb);
                    assert_eq!(q.to_i128(), Some(a / b));
                    assert_eq!(r.to_i128(), Some(a % b));
                }
                assert_eq!(ba.cmp(&bb), a.cmp(&b));
            }
        }
    }

    #[test]
    fn bigrat_operations_and_floor() {
        let a = BigRat::new(BigInt::from_i64(-7), BigInt::from_i64(2));
        assert_eq!(a.floor(), BigInt::from_i64(-4));
        let b = BigRat::new(BigInt::from_i64(7), BigInt::from_i64(2));
        assert_eq!(b.floor(), BigInt::from_i64(3));
        let c = BigRat::new(BigInt::from_i64(-6), BigInt::from_i64(2));
        assert!(c.is_integer());
        assert_eq!(c.floor(), BigInt::from_i64(-3));
        assert_eq!(&a + &b, BigRat::zero());
        assert_eq!(&b / &b, BigRat::one());
    }
}
