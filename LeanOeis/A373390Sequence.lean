import LeanOeis.A373390PrimeOrder

namespace A373390

open A256224PrimePowers (Prime)
open A373860Surjectivity (gcd_gt_of_dvd)

/-- The first accepted natural in a bounded forward search, or zero. -/
def firstTrue (test : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if test start then start else firstTrue test (start + 1) fuel

theorem firstTrue_spec (test : Nat → Bool) {start fuel : Nat}
    (h : ∃ v, start ≤ v ∧ v < start + fuel ∧ test v = true) :
    test (firstTrue test start fuel) = true ∧
      ∀ v, start ≤ v → test v = true → firstTrue test start fuel ≤ v := by
  induction fuel generalizing start with
  | zero =>
    obtain ⟨v, hv, hv', _⟩ := h
    omega
  | succ fuel ih =>
    by_cases ht : test start = true
    · simpa [firstTrue, ht] using
        And.intro ht (fun (v : Nat) (hv : start ≤ v) (_ : test v = true) => hv)
    · obtain ⟨v, hv, hv', he⟩ := h
      have hne : v ≠ start := fun e => ht (e ▸ he)
      obtain ⟨hfound, hleast⟩ := ih (start := start + 1) ⟨v, by omega, by omega, he⟩
      simp only [firstTrue, if_neg ht]
      refine ⟨hfound, fun w hw ht' => hleast w ?_ ht'⟩
      have hne : w ≠ start := fun e => ht (e ▸ ht')
      omega

def maxSeen (seen : List Nat) : Nat := seen.foldr max 0

theorem seen_le {seen : List Nat} {v : Nat} (h : v ∈ seen) : v ≤ maxSeen seen := by
  induction seen with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

private structure History where
  current : Nat
  previous : Nat
  older : List Nat

private def History.past (s : History) : List Nat := s.previous :: s.older

private def qualifies (link : Nat → Nat → Bool) (s : History) (v : Nat) : Bool :=
  decide (0 < v ∧ s.current.Coprime v ∧ v ∉ s.current :: s.past) &&
    s.past.any (fun w => link s.current w && decide (1 < w.gcd v))

private theorem qualifies_iff (link : Nat → Nat → Bool) (s : History) (v : Nat) :
    qualifies link s v = true ↔
      0 < v ∧ s.current.Coprime v ∧ v ∉ s.current :: s.past ∧
        ∃ w ∈ s.past, link s.current w = true ∧ 1 < w.gcd v := by
  simp [qualifies, List.any_eq_true, and_assoc]

private def candidate (s : History) : Nat :=
  s.previous * (1 + (maxSeen (s.current :: s.past) + 1) * s.current)

private def next (link : Nat → Nat → Bool) (s : History) : Nat := firstTrue (qualifies link s) 1 (candidate s)

private theorem candidate_qualifies {link : Nat → Nat → Bool}
    (accepts : ∀ x y, x.Coprime y → link x y = true)
    {s : History} (hc : 1 < s.current)
    (hp : 1 < s.previous) (hcop : s.current.Coprime s.previous) :
    qualifies link s (candidate s) = true := by
  apply (qualifies_iff _ _ _).mpr
  let B := maxSeen (s.current :: s.past)
  have hl : B < candidate s := by
    have hm := Nat.mul_le_mul_left (B + 1) (show 1 ≤ s.current by omega)
    have hp' := Nat.mul_le_mul_right (1 + (B + 1) * s.current) (show 1 ≤ s.previous by omega)
    rw [Nat.mul_one] at hm
    rw [Nat.one_mul] at hp'
    change B < s.previous * (1 + (B + 1) * s.current)
    omega
  have hpv : 0 < candidate s := by omega
  have hcd : s.current.Coprime (1 + (B + 1) * s.current) := by
    change s.current.gcd (1 + (B + 1) * s.current) = 1
    rw [Nat.gcd_add_mul_right_right, Nat.gcd_one_right]
  refine ⟨hpv, hcop.mul_right hcd, fun h => ?_, ?_⟩
  · have hh := seen_le h
    change candidate s ≤ B at hh
    omega
  · exact ⟨s.previous, by simp [History.past], accepts _ _ hcop,
      gcd_gt_of_dvd hp hpv (Nat.dvd_refl _) (Nat.dvd_mul_right _ _)⟩

private theorem next_spec {link : Nat → Nat → Bool}
    (accepts : ∀ x y, x.Coprime y → link x y = true)
    {s : History} (hc : 1 < s.current)
    (hp : 1 < s.previous) (hcop : s.current.Coprime s.previous) :
    qualifies link s (next link s) = true ∧ ∀ v, 0 < v → qualifies link s v = true → next link s ≤ v := by
  have ht := candidate_qualifies accepts hc hp hcop
  have hv := (qualifies_iff _ _ _).mp ht |>.1
  exact firstTrue_spec (qualifies link s) ⟨candidate s, hv, by omega, ht⟩

private def history (link : Nat → Nat → Bool) : Nat → History
  | 0 => ⟨3, 2, [1]⟩
  | k + 1 =>
    let s := history link k
    ⟨next link s, s.current, s.past⟩

/-- The sequence using the supplied restriction on the earlier witness.
Index zero is an auxiliary value. -/
def termWith (link : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | k + 3 => (history link k).current

private theorem history_good {link : Nat → Nat → Bool}
    (accepts : ∀ x y, x.Coprime y → link x y = true) (k : Nat) :
    1 < (history link k).current ∧ 1 < (history link k).previous ∧
      (history link k).current.Coprime (history link k).previous := by
  induction k with
  | zero => change 1 < 3 ∧ 1 < 2 ∧ (3 : Nat).Coprime 2; decide
  | succ k ih =>
    obtain ⟨hpos, hcop, _, w, _, _, hg⟩ :=
      (qualifies_iff _ _ _).mp (next_spec accepts ih.1 ih.2.1 ih.2.2).1
    exact ⟨Nat.lt_of_lt_of_le hg (Nat.gcd_le_right w hpos), ih.1, hcop.symm⟩

private theorem past_iff (link : Nat → Nat → Bool) (k v : Nat) : v ∈ (history link k).past ↔
    ∃ i, 0 < i ∧ i < k + 3 ∧ termWith link i = v := by
  induction k with
  | zero =>
    change v ∈ [2, 1] ↔ ∃ i, 0 < i ∧ i < 0 + 3 ∧ termWith link i = v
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
    change v ∈ termWith link (k + 3) :: (history link k).past ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, hi', he⟩)
      · exact ⟨k + 3, by omega, by omega, h.symm⟩
      · exact ⟨i, hi, by omega, he⟩
    · rintro ⟨i, hi, hi', he⟩
      by_cases h : i = k + 3
      · exact Or.inl (h ▸ he.symm)
      · exact Or.inr ⟨i, hi, by omega, he⟩

private theorem local_eligible (link : Nat → Nat → Bool) (k v : Nat) :
    qualifies link (history link k) v = true ↔ EligibleWith link (termWith link) (k + 3) v := by
  rw [qualifies_iff]
  change (0 < v ∧ (termWith link (k + 3)).Coprime v ∧ v ∉ termWith link (k + 3) :: (history link k).past ∧
      ∃ w ∈ (history link k).past, link (termWith link (k + 3)) w = true ∧ 1 < w.gcd v) ↔ _
  simp only [EligibleWith, List.mem_cons, past_iff]
  constructor
  · rintro ⟨hv, hc, hf, w, ⟨i, hi, hin, he⟩, hlink, hg⟩
    refine ⟨hv, hc, ⟨i, hi, hin, he ▸ hlink, he ▸ hg⟩, fun i hi hi' he => hf ?_⟩
    rcases Nat.lt_or_eq_of_le hi' with h | rfl
    · exact Or.inr ⟨i, hi, h, he⟩
    · exact Or.inl he.symm
  · rintro ⟨hv, hc, ⟨i, hi, hin, hlink, hg⟩, hf⟩
    refine ⟨hv, hc, ?_, termWith link i, ⟨i, hi, hin, rfl⟩, hlink, hg⟩
    rintro (h | ⟨j, hj, hj', he⟩)
    · exact hf (k + 3) (by omega) (by omega) h.symm
    · exact hf j hj (by omega) he

theorem follows_rule_with (link : Nat → Nat → Bool)
    (accepts : ∀ x y, x.Coprime y → link x y = true) : RuleWith link (termWith link) := by
  refine ⟨rfl, rfl, rfl, rfl, fun n hn => ?_⟩
  let k := n - 3
  have he : n = k + 3 := by dsimp [k]; omega
  rw [he]
  have hm : termWith link (k + 3 + 1) = next link (history link k) := rfl
  rw [hm]
  obtain ⟨hnext, hmin⟩ := next_spec accepts
    (history_good accepts k).1 (history_good accepts k).2.1 (history_good accepts k).2.2
  exact ⟨(local_eligible link k _).mp hnext, fun v hv => hmin v hv.1 ((local_eligible link k _).mpr hv)⟩

theorem unique_rule_with {link : Nat → Nat → Bool}
    (accepts : ∀ x y, x.Coprime y → link x y = true)
    {b : Nat → Nat} (hb : RuleWith link b) : b = termWith link := by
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
      have he (v : Nat) : EligibleWith link b k v ↔ EligibleWith link (termWith link) k v := by
        unfold EligibleWith
        rw [ih k (by omega)]
        constructor
        · rintro ⟨hv, hc, ⟨i, hi, hin, hlink, hg⟩, hf⟩
          exact ⟨hv, hc, ⟨i, hi, hin, ih i (by omega) ▸ hlink, ih i (by omega) ▸ hg⟩,
            fun j hj hj' => ih j (by omega) ▸ hf j hj hj'⟩
        · rintro ⟨hv, hc, ⟨i, hi, hin, hlink, hg⟩, hf⟩
          exact ⟨hv, hc, ⟨i, hi, hin, (ih i (by omega)).symm ▸ hlink, (ih i (by omega)).symm ▸ hg⟩,
            fun j hj hj' => (ih j (by omega)).symm ▸ hf j hj hj'⟩
      obtain ⟨hba, hbm⟩ := hb.choose k hk.1
      obtain ⟨haa, ham⟩ := (follows_rule_with link accepts).choose k hk.1
      rw [← hk.2]
      exact Nat.le_antisymm (hbm _ ((he _).mpr haa)) (ham _ ((he _).mp hba))

/-- The positive-index A373390 sequence. -/
def a : Nat → Nat := termWith anyLink

theorem follows_rule : Rule a :=
  follows_rule_with anyLink (fun _ _ _ => rfl)

theorem unique_rule {b : Nat → Nat} (hb : Rule b) : b = a :=
  unique_rule_with (fun _ _ _ => rfl) hb

/-- Agreement with the first 24 positive-index values listed in OEIS. -/
theorem oeis_prefix :
    (List.range 24).map (fun n => a (n + 1)) =
      [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 7, 10, 21, 16, 25, 12, 35, 18, 49, 20, 27, 22, 39, 11] := by
  decide

/-- The complete Left to Solve target for A373390. The unique-existence
clause is expanded into its witness and uniqueness conjuncts. -/
theorem main :
    (∀ p : Nat, Prime p → 3 < p →
      (∃ j, 0 < j ∧ a j = p) ∧
      ∀ j, 0 < j → a j = p →
        ∃ i, (0 < i ∧ i < j ∧ p ∣ a i) ∧
          ∀ k, (0 < k ∧ k < j ∧ p ∣ a k) → k = i) ∧
    (∀ p q : Nat, Prime p → Prime q → p < q →
      (∀ i j, 0 < i → 0 < j → a i = p → a j = q → i < j) ∧
      ∀ j, 0 < j → q ∣ a j → ∃ i, 0 < i ∧ i < j ∧ p ∣ a i) := by
  exact ⟨fun _ hp hp3 => ⟨every_prime_occurs follows_rule hp,
      fun _ hj he => unique_prior_factor follows_rule hp hp3 hj he⟩,
    fun _ _ hp hq hpq =>
      ⟨fun _ _ hi hj he he' => prime_value_order follows_rule hp hq hpq hi hj he he',
        fun _ hj hd => smaller_factor_first follows_rule hp hq hpq hj hd⟩⟩

#print axioms follows_rule
#print axioms unique_rule
#print axioms oeis_prefix
#print axioms main

end A373390
