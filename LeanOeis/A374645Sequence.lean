import LeanOeis.A374645Permutation
import LeanOeis.A373390Sequence

namespace A374645

open A373390 (EligibleWith firstTrue firstTrue_spec maxSeen seen_le)
open A373860Surjectivity (gcd_gt_of_dvd)

private structure History where
  current : Nat
  earlier : List Nat
  base : Nat

private def qualifies (s : History) (v : Nat) : Bool :=
  decide (0 < v ∧ s.current.Coprime v ∧ v ∉ s.current :: s.earlier) &&
    s.earlier.any (fun w => linkedWitness s.current w && decide (1 < w.gcd v))

private theorem qualifies_iff (s : History) (v : Nat) :
    qualifies s v = true ↔ 0 < v ∧ s.current.Coprime v ∧ v ∉ s.current :: s.earlier ∧
      ∃ w ∈ s.earlier, 1 < s.current.gcd w ∧ 1 < w.gcd v := by
  simp [qualifies, linkedWitness, List.any_eq_true, and_assoc]

private def Good (s : History) : Prop :=
  1 < s.current ∧ 1 < s.base ∧ s.current.Coprime s.base ∧
    ∃ w ∈ s.earlier, 1 < s.current.gcd w ∧ 1 < w.gcd s.base

private def candidate (s : History) : Nat :=
  s.base * (1 + (maxSeen (s.current :: s.earlier) + 1) * s.current)

private def next (s : History) : Nat :=
  firstTrue (qualifies s) 1 (candidate s)

private theorem candidate_qualifies {s : History} (h : Good s) :
    qualifies s (candidate s) = true := by
  obtain ⟨hc, hb, hcop, w, hw, hcow, hbaw⟩ := h
  apply (qualifies_iff _ _).mpr
  let B := maxSeen (s.current :: s.earlier)
  have hl : B < candidate s := by
    have hm := Nat.mul_le_mul_left (B + 1) (show 1 ≤ s.current by omega)
    have hb' := Nat.mul_le_mul_right (1 + (B + 1) * s.current) (show 1 ≤ s.base by omega)
    rw [Nat.mul_one] at hm
    rw [Nat.one_mul] at hb'
    change B < s.base * (1 + (B + 1) * s.current)
    omega
  have hv : 0 < candidate s := by omega
  have hcd : s.current.Coprime (1 + (B + 1) * s.current) := by
    change s.current.gcd (1 + (B + 1) * s.current) = 1
    rw [Nat.gcd_add_mul_right_right, Nat.gcd_one_right]
  refine ⟨hv, hcop.mul_right hcd, fun hm => ?_, w, hw, hcow, ?_⟩
  · have hh := seen_le hm
    change candidate s ≤ B at hh
    omega
  · exact gcd_gt_of_dvd hbaw hv (Nat.gcd_dvd_left _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right _ _))

private theorem next_spec {s : History} (h : Good s) :
    qualifies s (next s) = true ∧ ∀ v, 0 < v → qualifies s v = true → next s ≤ v := by
  have ht := candidate_qualifies h
  have hp := (qualifies_iff _ _).mp ht |>.1
  exact firstTrue_spec (qualifies s) ⟨candidate s, by omega, by omega, ht⟩

private def history : Nat → History
  | 0 => ⟨2, [6, 1], 3⟩
  | k + 1 =>
    let s := history k
    ⟨next s, s.current :: s.earlier, s.current⟩

/-- The positive-index greedy sequence A374645. -/
def a : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | k + 3 => (history k).current

private theorem history_good (k : Nat) : Good (history k) := by
  induction k with
  | zero =>
    refine ⟨by decide, by decide, by decide, 6, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨hpos, hcop, _, w, hw, hp, hg⟩ :=
      (qualifies_iff _ _).mp (next_spec ih).1
    refine ⟨Nat.lt_of_lt_of_le hg (Nat.gcd_le_right w hpos), ih.1, hcop.symm, w, ?_, ?_, ?_⟩
    · exact List.mem_cons.mpr (Or.inr hw)
    · rwa [Nat.gcd_comm]
    · rwa [Nat.gcd_comm]

private theorem earlier_iff (k v : Nat) : v ∈ (history k).earlier ↔
    ∃ i, 0 < i ∧ i < k + 3 ∧ a i = v := by
  induction k with
  | zero =>
    change v ∈ [6, 1] ↔ ∃ i, 0 < i ∧ i < 0 + 3 ∧ a i = v
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨i, hi, hi', he⟩
      have hc : i = 1 ∨ i = 2 := by omega
      rcases hc with rfl | rfl
      · exact Or.inr he.symm
      · exact Or.inl he.symm
  | succ k ih =>
    change v ∈ a (k + 3) :: (history k).earlier ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, hi', he⟩)
      · exact ⟨k + 3, by omega, by omega, h.symm⟩
      · exact ⟨i, hi, by omega, he⟩
    · rintro ⟨i, hi, hi', he⟩
      by_cases h : i = k + 3
      · exact Or.inl (h ▸ he.symm)
      · exact Or.inr ⟨i, hi, by omega, he⟩

private theorem local_eligible (k v : Nat) :
    qualifies (history k) v = true ↔ Eligible a (k + 3) v := by
  rw [qualifies_iff]
  change (0 < v ∧ (a (k + 3)).Coprime v ∧ v ∉ a (k + 3) :: (history k).earlier ∧
    ∃ w ∈ (history k).earlier, 1 < (a (k + 3)).gcd w ∧ 1 < w.gcd v) ↔ _
  simp only [EligibleWith, linkedWitness, decide_eq_true_eq, List.mem_cons, earlier_iff]
  constructor
  · rintro ⟨hv, hc, hf, w, ⟨i, hi, hin, he⟩, hl, hg⟩
    refine ⟨hv, hc, ⟨i, hi, hin, he ▸ hl, he ▸ hg⟩, fun j hj hj' he' => hf ?_⟩
    rcases Nat.lt_or_eq_of_le hj' with h | rfl
    · exact Or.inr ⟨j, hj, h, he'⟩
    · exact Or.inl he'.symm
  · rintro ⟨hv, hc, ⟨i, hi, hin, hl, hg⟩, hf⟩
    refine ⟨hv, hc, ?_, a i, ⟨i, hi, hin, rfl⟩, hl, hg⟩
    rintro (h | ⟨j, hj, hj', he⟩)
    · exact hf (k + 3) (by omega) (by omega) h.symm
    · exact hf j hj (by omega) he

theorem follows_rule : Rule a := by
  refine ⟨rfl, rfl, rfl, rfl, fun n hn => ?_⟩
  let k := n - 3
  have he : n = k + 3 := by dsimp [k]; omega
  rw [he]
  have hm : a (k + 3 + 1) = next (history k) := rfl
  rw [hm]
  obtain ⟨hq, hmin⟩ := next_spec (history_good k)
  exact ⟨(local_eligible k _).mp hq, fun v hv => hmin v hv.1 ((local_eligible k _).mpr hv)⟩

theorem unique_rule {b : Nat → Nat} (hb : Rule b) : b = a := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 3
    · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact hb.zero
      · exact hb.first
      · exact hb.second
      · exact hb.third
    · let k := n - 1
      have hk : 3 ≤ k ∧ k + 1 = n := by dsimp [k]; omega
      have he (v : Nat) : Eligible b k v ↔ Eligible a k v := by
        unfold Eligible EligibleWith
        rw [ih k (by omega)]
        constructor
        · rintro ⟨hv, hc, ⟨i, hi, hin, hl, hg⟩, hf⟩
          exact ⟨hv, hc, ⟨i, hi, hin, ih i (by omega) ▸ hl, ih i (by omega) ▸ hg⟩,
            fun j hj hj' => ih j (by omega) ▸ hf j hj hj'⟩
        · rintro ⟨hv, hc, ⟨i, hi, hin, hl, hg⟩, hf⟩
          exact ⟨hv, hc, ⟨i, hi, hin, (ih i (by omega)).symm ▸ hl,
            (ih i (by omega)).symm ▸ hg⟩,
            fun j hj hj' => (ih j (by omega)).symm ▸ hf j hj hj'⟩
      obtain ⟨hba, hbm⟩ := hb.choose k hk.1
      obtain ⟨haa, ham⟩ := follows_rule.choose k hk.1
      rw [← hk.2]
      exact Nat.le_antisymm (hbm _ ((he _).mpr haa)) (ham _ ((he _).mp hba))

theorem oeis_prefix :
    (List.range 24).map (fun n => a (n + 1)) =
      [1, 6, 2, 3, 4, 9, 8, 15, 14, 27, 5, 12, 7, 10, 21, 16, 25, 18, 35, 22, 39, 20, 11, 24] := by
  decide

/-- The full permutation conjecture for A374645. -/
theorem main :
    (∀ i j : Nat, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : Nat, 1 ≤ m → ∃ n : Nat, 1 ≤ n ∧ a n = m) := by
  exact ⟨fun _ _ _ _ he => follows_rule.injective he,
    fun _ hv => surjective_positive follows_rule hv⟩

#print axioms follows_rule
#print axioms unique_rule
#print axioms oeis_prefix
#print axioms main

end A374645
