namespace Population

abbrev Trace := Nat → List State

def Fires (rule : Rule) (before after : List State) : Prop :=
  ∃ rest, before.Perm (rule.1 ++ rest) ∧ after.Perm (rule.2 ++ rest)

-- An enabled action may wait any finite time. If it stays enabled it must run.
def FairRun (rules fair : Rules) (initial : List State) (trace : Trace) : Prop :=
  trace 0 = initial ∧
  (∀ t, trace (t + 1) = trace t ∨ ∃ r ∈ rules, Fires r (trace t) (trace (t + 1))) ∧
  (∀ r ∈ fair, ∀ t, (∀ k ≥ t, ∃ rest, (trace k).Perm (r.1 ++ rest)) →
     ∃ k ≥ t, Fires r (trace k) (trace (k + 1)))

def work (weight : State → Nat) (agents : List State) : Nat :=
  (agents.map weight).sum

theorem sameWork (weight : State → Nat) {a b : List State} (h : a.Perm b) :
    work weight a = work weight b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [work] at *; omega
  | swap => simp [work]; omega
  | trans _ _ left right => exact left.trans right

def HasExit (fair : Rules) (goal s : State) : Prop :=
  s = goal ∨ ∃ r ∈ fair, r.1 = [s] ∧ r.1 ≠ r.2

theorem progress (rules fair : Rules) (initial : List State) (goal : State)
    (weight : State → Nat)
    (subset : ∀ r ∈ fair, r ∈ rules)
    (decreases : ∀ r ∈ rules, r.1.Perm r.2 ∨ work weight r.2 < work weight r.1)
    (start : ∀ s ∈ initial, HasExit fair goal s)
    (produced : ∀ r ∈ rules, ∀ s ∈ r.2, HasExit fair goal s)
    (trace : Trace) (run : FairRun rules fair initial trace) :
    ∃ t, ∀ k ≥ t, ∀ s ∈ trace k, s = goal := by
  obtain ⟨init, step, fairness⟩ := run
  have drops (r : Rule) (h : work weight r.2 < work weight r.1) (t : Nat)
      (fired : Fires r (trace t) (trace (t + 1))) :
      work weight (trace (t + 1)) < work weight (trace t) := by
    obtain ⟨rest, pre, post⟩ := fired
    rw [sameWork weight pre, sameWork weight post]
    simp [work] at *
    omega
  have exits : ∀ t, ∀ s ∈ trace t, HasExit fair goal s := by
    intro t
    induction t with
    | zero => rw [init]; exact start
    | succ t ih =>
      rcases step t with eq | ⟨r, allowed, rest, pre, post⟩
      · rw [eq]; exact ih
      intro s mem
      rcases List.mem_append.mp (post.mem_iff.mp mem) with out | kept
      · exact produced r allowed s out
      · exact ih s (pre.mem_iff.mpr (List.mem_append.mpr (.inr kept)))
  -- Natural-valued work has a minimum on this trace.
  have minimum : ∃ t, ∀ k, work weight (trace t) ≤ work weight (trace k) := by
    suffices ∀ n t, work weight (trace t) = n →
        ∃ m, ∀ k, work weight (trace m) ≤ work weight (trace k) from this _ 0 rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t eq
      by_cases less : ∃ k, work weight (trace k) < n
      · obtain ⟨k, h⟩ := less
        exact ih _ h k rfl
      · exact ⟨t, fun k => by rw [eq]; exact Nat.le_of_not_gt (fun h => less ⟨k, h⟩)⟩
  obtain ⟨t, least⟩ := minimum
  have stable (k : Nat) (le : k ≥ t) : (trace k).Perm (trace t) := by
    induction le with
    | refl => exact List.Perm.refl _
    | @step k _ ih =>
      rcases step k with eq | ⟨r, allowed, fired⟩
      · rw [eq]; exact ih
      rcases decreases r allowed with same | strict
      · obtain ⟨rest, pre, post⟩ := fired
        exact post.trans (((same.append_right rest).symm.trans pre.symm).trans ih)
      have h := drops r strict k fired
      rw [sameWork weight ih] at h
      exact False.elim (Nat.not_lt_of_ge (least _) h)
  refine ⟨t, ?_⟩
  intro k le s mem
  have present := (stable k le).mem_iff.mp mem
  rcases exits t s present with done | ⟨r, enabled, single, different⟩
  · exact done
  have continuous : ∀ j ≥ t, ∃ rest, (trace j).Perm (r.1 ++ rest) := by
    intro j later
    rw [single]
    exact ⟨_, (stable j later).trans (List.perm_cons_erase present)⟩
  obtain ⟨j, later, fired⟩ := fairness r enabled t continuous
  have changed : ¬ r.1.Perm r.2 := by
    intro same
    apply different
    rw [single] at same ⊢
    symm
    simpa using same.symm
  have strict := (decreases r (subset r enabled)).resolve_left changed
  have h := drops r strict j fired
  rw [sameWork weight (stable j later)] at h
  exact False.elim (Nat.not_lt_of_ge (least _) h)

end Population
