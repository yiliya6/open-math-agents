import LeanOeis.A373860Surjectivity

namespace A373860Sequence

open A373860Surjectivity

private def leastWithin (test : Nat → Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 => if test start then some start else leastWithin test (start + 1) fuel

private theorem leastWithin_spec (test : Nat → Bool) {start fuel : Nat}
    (h : ∃ v, start ≤ v ∧ v < start + fuel ∧ test v = true) :
    ∃ n, leastWithin test start fuel = some n ∧ test n = true ∧
      ∀ v, start ≤ v → test v = true → n ≤ v := by
  induction fuel generalizing start with
  | zero =>
    obtain ⟨v, hv, hv', _⟩ := h
    omega
  | succ fuel ih =>
    by_cases ht : test start = true
    · exact ⟨start, by simp [leastWithin, ht], ht, fun _ hle _ => hle⟩
    · obtain ⟨v, hv, hv', he⟩ := h
      have hne : v ≠ start := fun h => ht (h ▸ he)
      obtain ⟨n, hn, htest, hm⟩ := ih (start := start + 1) ⟨v, by omega, by omega, he⟩
      refine ⟨n, by simpa [leastWithin, ht] using hn, htest, fun w hw htest' => ?_⟩
      have hne : w ≠ start := fun h => ht (h ▸ htest')
      exact hm w (by omega) htest'

private def maxSeen (seen : List Nat) : Nat := seen.foldr max 0

private theorem seen_le {seen : List Nat} {v : Nat} (h : v ∈ seen) : v ≤ maxSeen seen := by
  induction seen with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

private def eligible (r : Nat) (seen : List Nat) (v : Nat) : Bool :=
  decide (0 < v ∧ 1 < r.gcd v ∧ v ∉ seen)

private def leastFree (r : Nat) (seen : List Nat) : Nat :=
  (leastWithin (eligible r seen) 1 (r * (maxSeen seen + 1))).getD 0

private theorem leastFree_spec {r : Nat} (hr : 1 < r) (seen : List Nat) :
    1 < leastFree r seen ∧ 1 < r.gcd (leastFree r seen) ∧ leastFree r seen ∉ seen ∧
    ∀ v, 0 < v → 1 < r.gcd v → v ∉ seen → leastFree r seen ≤ v := by
  let M := r * (maxSeen seen + 1)
  have hM : maxSeen seen < M := by
    have hh := Nat.mul_le_mul_right (maxSeen seen + 1) (show 1 ≤ r by omega)
    rw [Nat.one_mul] at hh
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hh
  have hp : 0 < M := by omega
  obtain ⟨v, hv, htest, hleast⟩ := leastWithin_spec (eligible r seen) (start := 1) (fuel := M)
    ⟨M, by omega, by omega, decide_eq_true ⟨hp, gcd_gt_of_dvd hr hp (Nat.dvd_refl r)
      (Nat.dvd_mul_right _ _), fun h => Nat.not_le_of_lt hM (seen_le h)⟩⟩
  have hm : leastFree r seen = v := by unfold leastFree; rw [hv]; rfl
  obtain ⟨hvp, hvg, hfresh⟩ : 0 < v ∧ 1 < r.gcd v ∧ v ∉ seen := of_decide_eq_true htest
  rw [hm]
  have hle := Nat.gcd_le_right r hvp
  exact ⟨by omega, hvg, hfresh, fun x hx hg hmem => hleast x hx (decide_eq_true ⟨hx, hg, hmem⟩)⟩

private structure History where
  current : Nat
  previousEven : Nat
  previousOdd : Nat
  seen : List Nat

private def referenceValue (s : History) : Nat :=
  if s.current % 2 = 0 then s.previousEven else s.previousOdd

private def outcome (s : History) : Nat := leastFree (referenceValue s) s.seen

private def advance (s : History) : History :=
  if s.current % 2 = 0 then
    ⟨outcome s, s.current, s.previousOdd, outcome s :: s.seen⟩
  else
    ⟨outcome s, s.previousEven, s.current, outcome s :: s.seen⟩

private def history : Nat → History
  | 0 => ⟨4, 2, 3, [4, 3, 2, 1]⟩
  | k + 1 => advance (history k)

def term : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k + 3 => (history k).current

private theorem term_next (k : Nat) : term (k + 4) = outcome (history k) := by
  change (advance (history k)).current = _
  unfold advance
  split <;> rfl

private theorem history_good (k : Nat) :
    1 < (history k).current ∧ 1 < (history k).previousEven ∧ 1 < (history k).previousOdd := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hp : (history k).current % 2 = 0
    · have hr : 1 < referenceValue (history k) := by simpa [referenceValue, hp] using ih.2.1
      have hnext := (leastFree_spec hr (history k).seen).1
      simpa [history, advance, outcome, hp] using And.intro hnext (And.intro ih.1 ih.2.2)
    · have hr : 1 < referenceValue (history k) := by simpa [referenceValue, hp] using ih.2.2
      have hnext := (leastFree_spec hr (history k).seen).1
      simpa [history, advance, outcome, hp] using And.intro hnext (And.intro ih.2.1 ih.1)

private theorem outcome_spec (k : Nat) :
    1 < term (k + 4) ∧ 1 < (referenceValue (history k)).gcd (term (k + 4)) ∧
    term (k + 4) ∉ (history k).seen ∧
      ∀ v, 0 < v → 1 < (referenceValue (history k)).gcd v → v ∉ (history k).seen → term (k + 4) ≤ v := by
  rw [term_next]
  have hp := history_good k
  have hr : 1 < referenceValue (history k) := by
    unfold referenceValue
    split
    · exact hp.2.1
    · exact hp.2.2
  exact leastFree_spec hr (history k).seen

private theorem seen_iff (k v : Nat) : v ∈ (history k).seen ↔ ∃ i ≤ k + 3, term i = v := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp only [history, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
    · rintro ⟨i, hi, he⟩
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> simp [history, term] at he ⊢ <;> omega
  | succ k ih =>
    have hs : (history (k + 1)).seen = outcome (history k) :: (history k).seen := by
      simp only [history, advance]
      split <;> rfl
    rw [hs, List.mem_cons, ← term_next, ih]
    constructor
    · rintro (h | ⟨i, hi, he⟩)
      · exact ⟨k + 4, by omega, h.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i = k + 4
      · subst i
        exact Or.inl he.symm
      · exact Or.inr ⟨i, by omega, he⟩

private def Cached (n parity value : Nat) : Prop :=
  ∃ j < n, term j = value ∧ term j % 2 = parity ∧
    ∀ k, j < k → k < n → term k % 2 ≠ parity

private theorem extend_cache {n b v : Nat} (h : Cached n b v) :
    Cached (n + 1) b (if term n % 2 = b then term n else v) := by
  by_cases hp : term n % 2 = b
  · rw [if_pos hp]
    exact ⟨n, by omega, rfl, hp, fun _ hi hl => by omega⟩
  · rw [if_neg hp]
    obtain ⟨j, hj, hv, hb, hlast⟩ := h
    refine ⟨j, by omega, hv, hb, fun k hk hk' => ?_⟩
    by_cases he : k = n
    · exact he.symm ▸ hp
    · exact hlast k hk (by omega)

private theorem history_cache (k : Nat) :
    Cached (k + 3) 0 (history k).previousEven ∧ Cached (k + 3) 1 (history k).previousOdd := by
  induction k with
  | zero =>
    refine ⟨⟨1, by decide, rfl, by decide, ?_⟩, ⟨2, by decide, rfl, by decide, ?_⟩⟩
    · intro i hi hl
      have he : i = 2 := by omega
      subst i
      decide
    · intro i hi hl
      omega
  | succ k ih =>
    have he := extend_cache ih.1
    have ho := extend_cache ih.2
    have hpar : (history k).current % 2 = term (k + 3) % 2 := rfl
    rw [← hpar] at he ho
    have ht : term (k + 3) = (history k).current := rfl
    rw [ht] at he ho
    by_cases he0 : (history k).current % 2 = 0
    · have he1 : (history k).current % 2 ≠ 1 := by omega
      simp only [if_pos he0, if_neg he1] at he ho
      simpa only [history, advance, if_pos he0] using And.intro he ho
    · have he1 : (history k).current % 2 = 1 := by omega
      simp only [if_neg he0, if_pos he1] at he ho
      simpa only [history, advance, if_neg he0] using And.intro he ho

private theorem reference_spec (k : Nat) :
    ∃ j, Reference term (k + 3) j ∧ term j = referenceValue (history k) := by
  let b := (history k).current % 2
  have h : Cached (k + 3) b (referenceValue (history k)) := by
    by_cases he : b = 0
    · unfold referenceValue
      rw [if_pos he, he]
      exact (history_cache k).1
    · unfold referenceValue
      rw [if_neg he, show b = 1 by dsimp [b] at *; omega]
      exact (history_cache k).2
  obtain ⟨j, hj, hv, hp, hm⟩ := h
  exact ⟨j, ⟨hj, hp, hm⟩, hv⟩

private theorem separated {i j : Nat} (hij : i < j) : term i ≠ term j := by
  intro h
  by_cases hlt : j < 4
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [term, history] at h <;> omega
  · let k := j - 4
    have hj : j = k + 4 := by dsimp [k]; omega
    rw [hj] at h
    exact (outcome_spec k).2.2.1 ((seen_iff k _).mpr ⟨i, by omega, h⟩)

theorem follows_rule : Rule term := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    by_cases hlt : i < 3
    · have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h with rfl | rfl | rfl <;> decide
    · let k := i - 3
      have hi : i = k + 3 := by dsimp [k]; omega
      rw [hi]
      change 0 < (history k).current
      have := (history_good k).1
      omega
  · intro i j he
    by_cases h : i = j
    · exact h
    · have hcases : i < j ∨ j < i := by omega
      rcases hcases with hlt | hlt
      · exact False.elim (separated hlt he)
      · exact False.elim (separated hlt he.symm)
  · intro n hn
    let k := n - 3
    have he : n = k + 3 := by dsimp [k]; omega
    rw [he]
    obtain ⟨j, hj, hr⟩ := reference_spec k
    refine ⟨j, hj, ?_, ?_⟩
    · rw [hr]
      exact (outcome_spec k).2.1
    · intro v hv hg hno
      rw [hr] at hg
      exact (outcome_spec k).2.2.2 v hv hg (fun h => by
        obtain ⟨i, hi, heq⟩ := (seen_iff k v).mp h
        exact hno i hi heq)

/-- One-based A373860, with a dummy value at zero. -/
def sequence : Nat → Nat
  | 0 => 0
  | i + 1 => term i

/-- The permutation claim in A373860 and in Left to Solve A373860.R1.H1. -/
theorem positive_bijection :
    (∀ n, 1 ≤ n → 1 ≤ sequence n) ∧
    (∀ m n, 1 ≤ m → 1 ≤ n → sequence m = sequence n → m = n) ∧
    (∀ v, 1 ≤ v → ∃ n, 1 ≤ n ∧ sequence n = v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ i => exact follows_rule.positive i
  · intro m n hm hn he
    cases m with
    | zero => omega
    | succ i =>
      cases n with
      | zero => omega
      | succ j => exact congrArg Nat.succ (follows_rule.injective he)
  · intro v hv
    obtain ⟨i, hi⟩ := surjective_positive follows_rule v hv
    exact ⟨i + 1, by omega, hi⟩

theorem first_fifteen : (List.range 15).map term = [1, 2, 3, 4, 6, 8, 9, 12, 10, 14, 5, 15, 20, 7, 18] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem fixed_through_124 (n : Fin 124) :
    sequence (n.val + 1) = n.val + 1 ↔ n.val + 1 ∈ [1, 2, 3, 4, 16, 32, 124] := by
  revert n
  decide +kernel

end A373860Sequence

#print axioms A373860Sequence.follows_rule
#print axioms A373860Sequence.positive_bijection
#print axioms A373860Sequence.first_fifteen
#print axioms A373860Sequence.fixed_through_124
