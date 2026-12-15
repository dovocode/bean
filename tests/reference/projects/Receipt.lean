import Mathlib.Tactic.ToAdditive
import Mathlib.Tactic.ToDual
@[to_additive sumReceipt] def productReceipt (x : Nat) := x
@[to_dual oppositeReceipt] def directReceipt (x : Nat) := x
