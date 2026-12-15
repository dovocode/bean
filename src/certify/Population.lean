-- Agent order is irrelevant. Each step replaces a matching group of agents
-- and leaves every other agent in the same state.
namespace Population

abbrev State := Nat
abbrev Rule := List State × List State
abbrev Rules := List Rule

def count (watched agents : List State) : Nat :=
  (agents.filter (fun s => watched.contains s)).length

inductive Reachable (rules : Rules) (initial : List State) : List State → Prop where
  | start : Reachable rules initial initial
  | step {before after inputs outputs rest : List State}
      (previous : Reachable rules initial before)
      (allowed : (inputs, outputs) ∈ rules)
      (matchesBefore : before.Perm (inputs ++ rest))
      (matchesAfter : after.Perm (outputs ++ rest)) :
      Reachable rules initial after

def check (rules : Rules) (initial : List State) (other : State)
    (watched : List State) (limit : Nat) : Bool :=
  !watched.contains other &&
  decide (count watched initial ≤ limit) &&
  rules.all (fun r => decide (r.1.length = r.2.length ∧ count watched r.2 ≤ count watched r.1))

theorem sound (rules : Rules) (initial : List State) (other : State)
    (watched : List State) (limit : Nat)
    (accepted : check rules initial other watched limit = true)
    (extra : Nat) (agents : List State)
    (run : Reachable rules (initial ++ List.replicate extra other) agents) :
    count watched agents ≤ limit := by
  simp [check, List.all_eq_true] at accepted
  obtain ⟨⟨outside, base⟩, preserves⟩ := accepted
  induction run with
  | start =>
    simpa [count, List.filter_append, List.filter_replicate, outside] using base
  | @step before after inputs outputs rest previous allowed pre post ih =>
    have decreases := (preserves inputs outputs allowed).2
    have sameBefore := (pre.filter (fun s => watched.contains s)).length_eq
    have sameAfter := (post.filter (fun s => watched.contains s)).length_eq
    simp only [count, List.filter_append, List.length_append] at *
    omega


-- A requirement lists the minimum number of agents needed in each state.
abbrev Need := List (State × Nat)
def Covers (agents : List State) (need : Need) : Prop :=
  ∀ p ∈ need, agents.count p.1 ≥ p.2

-- No initial population can cover a forbidden pattern. If a rule could
-- produce one, its inputs and the unchanged agents already cover a pattern.
def closed (rules : Rules) (initial : List State) (other : State) (basis : List Need) : Bool :=
  basis.all fun goal =>
    goal.any (fun (s, n) => s != other && decide (initial.count s < n)) &&
    rules.all fun (inputs, outputs) =>
      basis.any fun pred =>
        pred.all fun (s, n) =>
          decide (n ≤ inputs.count s) ||
          goal.any fun (t, m) =>
            s == t && decide (n ≤ inputs.count s + (m - outputs.count s))

theorem avoids (rules : Rules) (initial : List State) (other : State) (basis : List Need)
    (accepted : closed rules initial other basis = true)
    (extra : Nat) (agents : List State)
    (run : Reachable rules (initial ++ List.replicate extra other) agents) :
    ∀ goal ∈ basis, ¬ Covers agents goal := by
  simp [closed, List.all_eq_true, List.any_eq_true] at accepted
  induction run with
  | start =>
    intro goal mem covered
    obtain ⟨s, n, inside, different, fewer⟩ := (accepted goal mem).1
    have needed := covered (s, n) inside
    simp [List.count_append, List.count_replicate, Ne.symm different] at needed
    omega
  | @step before after inputs outputs rest previous allowed pre post ih =>
    intro goal mem covered
    obtain ⟨pred, included, smaller⟩ := (accepted goal mem).2 inputs outputs allowed
    apply ih pred included
    rintro ⟨s, n⟩ inside
    change before.count s ≥ n
    rw [pre.count_eq, List.count_append]
    rcases smaller s n inside with h | ⟨t, m, member, same, h⟩
    · omega
    · subst t
      have needed : after.count s ≥ m := covered (s, m) member
      rw [post.count_eq, List.count_append] at needed
      omega

theorem count_le (watched agents : List State) :
    count watched agents ≤ (watched.map (fun s => agents.count s)).sum := by
  induction watched with
  | nil => simp [count]
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.le_trans _ (Nat.add_le_add_left ih (agents.count s))
    clear ih
    induction agents with
    | nil => simp [count]
    | cons x xs h =>
      by_cases eq : x = s
      · subst x
        simp [count, List.filter_cons] at *
        split <;> (try simp only [List.length_cons]) <;> omega
      · simp [count, List.filter_cons, eq] at *
        split <;> (try simp only [List.length_cons]) <;> omega
end Population
