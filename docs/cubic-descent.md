# Why two positive cubes cannot add up to a third cube

Run these commands from the repository root.

```sh
cargo run --offline -- verdict examples/solved/three_cubes.bean --offline --show-proof
cargo run --offline -- verdict examples/impossible/fermat_frontier.bean --emit-proof-terms
cargo run --offline -- verdict examples/solved/cubic_identities.bean
```

The first example uses natural numbers. The second uses signed integers.
The last example checks six algebraic identities with Bean's ordinary ring
rules. Try changing the first positive input to allow zero in the first
example. Bean finds that cubes with sides 0 and 1 add up to the cube with side 1.

## What Bean checks

The [native rule](../src/prove/descent.rs) checks a certificate containing
the three roots, evidence about their signs or nonzero values, a change
of coordinates and three linear factors. When replaying a program proof,
the kernel extracts the signed roots and checks the premises again before
comparing them with the certificate. The rule checks every residue
class used in the proof, the determinants, the possible units and polynomial
identities. The identities are homogeneous polynomials of known degree.
For instance, two binary cubic forms coincide if their difference at
`(1,t)` vanishes for four different values of `t`. A polynomial of degree at
most three with four roots is zero. This also fixes the coefficient at
`(0,1)`. The checks impose no upper bound on the inputs to the law.

The [theory checker](../src/certify/native/arithmetic.rs) first looks for
three cubes directly. This preserves repeated terms like `a³ + a³`,
constant cubes like `8`, and expressions like `(a + 1)³`. It can also
cancel common terms and check whether the three remaining terms are cubes.
It proves positivity of their factors using the assumptions. One root may
be unguarded if the other two terms have the same sign. If that root
were zero, those two terms could never cancel. The [program checker](../src/lean/descent.rs)
requires three nonzero roots and checks the actual definition of a cube helper.

**Trust boundary.** Bean trusts the Rust inference rule that connects
these checks using divisibility, Euclidean factorization and well-ordering.
The argument below explains that rule. Bean does not derive these general
number-theory facts from foundational proof terms. Lean and Rocq can
independently check the six algebraic identities. Export of the full
descent to those systems is blocked. Bean can save and replay the proof
with `emit bean` and `replay` for the theory example.

The proof uses mathematical integers. It gives no overflow guarantee for
fixed-width arithmetic in generated code.

## The descent

Since the cube of a negative number is negative, move all three cubes to
the same side. Suppose there are nonzero integers with

```text
x³ + y³ + z³ = 0.
```

Choose a solution with the smallest positive value of `|xyz|`.
A prime dividing two roots would divide the third. Dividing all roots
by it would give a smaller solution. So the roots are pairwise coprime.

### Find the root divisible by three

Checking the equation modulo 27 gives exactly one root divisible by 3
unless all three are divisible by 3. Coprimality rules out the latter.
Permute the roots to call the multiple of 3 `z`. The same check shows
that 9 divides `x + y`.

Set `s = (x + y) / 3` and `r = x - s`. Then `x = r + s` and
`y = 2s - r`. The number `s` is divisible by 3 and `r` is not.
A common divisor of `r,s` divides both `x,y`, so `r,s` are coprime.

### Turn a product into cubes

Write `N(r,s) = r² - rs + s²`. Expand the original equation to get

```text
x³ + y³ = 9s N(r,s)
(s/3) N(r,s) = (-z/3)³.
```

The norm is positive because `4N = (2r-s)² + 3s²` and the inputs cannot
both vanish. It is coprime to `s`, since a prime dividing both would
divide `r²`. Both factors on the left are therefore signed cubes.
Since `z` is nonzero, so is `s/3`. Also, 3 divides `s` but cannot divide
`N(r,s)`, which is congruent to `r²` modulo 3.

Here and below we use the following fact. In a Euclidean domain, if
pairwise coprime elements multiply to a cube, each is a cube times a unit.
Indeed each prime occurs in at most one element, and its exponent in the
product is a multiple of three. In the integers the only units are 1
and −1, both cubes.

### Find the three smaller cubes

Use the Eisenstein integers `r + sω`, where `ω² = -1 - ω`. Conjugation
replaces `ω` by `ω²`. Multiplying an element by its conjugate gives
its norm. This norm is multiplicative. It gives Euclidean division
because rounding both coordinates of a quotient to the nearest integer
leaves coordinate errors of magnitude at most 1/2. Their norm is at most
3/4, so the remainder has smaller norm than the divisor.

Let `α = r + sω`. The product of `α` and its conjugate is a cube.
Any common nonunit divisor would have norm greater than one dividing
both `N(r,s)` and the norm of their difference, `3s²`. This is impossible
because `N(r,s)` is coprime to `s` and 3 divides `s`.

Thus `α` is a unit times a cube. Units have norm one, so each coordinate
is between −1 and 1. Checking all such units and cube residues modulo 3,
only units 1 and −1 can give a second coordinate divisible by 3 and a
first coordinate indivisible by 3. Absorb the sign into the cube root.

Write `α = (p + qω)³`. A common prime of `p,q` would divide `r,s`.
Taking the coefficient of `ω` gives

```text
s/3 = p q (p - q) = p (-q) (q - p).
```

These three factors are pairwise coprime. Each pair of linear forms has
determinant 1 or −1, so a common divisor would divide both `p,q`.
Their product is a nonzero cube. Therefore the factors are nonzero
integer cubes, say `P³, Q³, R³`. Their sum is zero. The roots are again
pairwise coprime because a common prime would also divide their cubes.

### Check the decrease

The new solution has strictly smaller absolute product.

```text
|PQR|³ = |s/3| ≤ |s/3| N(r,s) = |z/3|³
|PQR| ≤ |z|/3 < |z| ≤ |xyz|.
```

This contradicts the choice of a smallest solution.
