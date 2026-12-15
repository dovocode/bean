import Tariffs

example (a b : Parcel) : price (.group a b) = price a + price b := by
  fail_if_success simp
  exact group_price a b

def main : IO Unit := do
  let bill := Parcel.group (5 : Nat) (7 : Nat)
  let encoded := Lean.toJson bill
  unless (Lean.fromJson? (α := Parcel) encoded).toOption == some bill do
    throw (IO.userError "bad parcel codec")
  IO.println (withFee bill plusFee 2)
