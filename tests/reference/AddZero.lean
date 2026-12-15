theorem add_zero (x : Nat) : ∃ y : Nat, x + 0 = y := by
  exact ⟨x, Nat.add_zero x⟩

theorem split (x : Nat) : ∃ a b : Nat, a + b = x := by
  exact ⟨x, 0, Nat.add_zero x⟩
