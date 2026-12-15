import Lean

/-- A shipment is one parcel or a group of shipments. -/
inductive Parcel where
  | single (price : Nat)
  | group (left right : Parcel)
  deriving Repr, DecidableEq, Hashable, Ord, Lean.ToJson, Lean.FromJson

structure Cents where
  value : Nat

instance : Coe Nat Cents := ⟨Cents.mk⟩
instance : Coe Cents Parcel := ⟨fun c => .single c.value⟩

def price : Parcel → Nat
  | .single n => n
  | .group l r => price l + price r

macro "withFee " x:term " plusFee " n:term : term =>
  `(let fee := $n; price $x + fee)

example : (let fee := Parcel.single 5; withFee fee plusFee 2) = 7 := by rfl

theorem group_price (left right : Parcel) :
    price (.group left right) = price left + price right := by rfl

example (f : Nat → Nat) (h : ∀ a, f a = a + 2) (p : Parcel)
    (under : f (price p) ≤ price p) : False := by grind

section
attribute [local simp] group_price
example (l r : Parcel) : price (.group l r) = price l + price r := by simp
end

def lookup (xs : List Nat) (n : Nat) : Option Nat :=
  match xs, n with
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: tail, i + 1 => lookup tail i
partial_fixpoint

example : lookup [5,7] 1 = some 7 := by rw [lookup, lookup]
