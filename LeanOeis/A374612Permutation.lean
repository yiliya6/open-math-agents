import LeanOeis.A373390Sequence

namespace A374612

open A256224PrimePowers (Prime Recurs prime_factor coprime_prime power_gt eventually_gt)
open A373860Surjectivity (gcd_gt_of_dvd)
open A373390 (RuleWith EligibleWith termWith follows_rule_with unique_rule_with
  prime_two not_dvd_of_coprime prefix_bound)

def link (previous earlier : Nat) : Bool := decide (previous.Coprime earlier)

abbrev Rule := RuleWith link

private theorem accepts (x y : Nat) (hc : x.Coprime y) : link x y = true :=
  decide_eq_true hc

/-- The prescribed greedy sequence, with auxiliary value zero at index zero. -/
def a : Nat → Nat := termWith link

theorem follows_rule : Rule a := follows_rule_with link accepts

theorem unique_rule {b : Nat → Nat} (hb : Rule b) : b = a :=
  unique_rule_with accepts hb

theorem oeis_prefix : (List.range 24).map (fun n => a (n + 1)) =
    [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 7, 10, 21, 16, 27, 20, 33, 26, 11, 12, 35, 13, 18] := by
  decide

/-- Any candidate multiple of two has the second seed as a witness if
the preceding term is odd. -/
private theorem even_eligible {b : Nat → Nat} (hb : Rule b) {n v : Nat}
    (hn : 3 ≤ n) (hv : 0 < v) (h2 : 2 ∣ v) (hc : (b n).Coprime v)
    (hf : ∀ i, 0 < i → i ≤ n → b i ≠ v) : EligibleWith link b n v := by
  have hcop : (b n).Coprime 2 := Nat.Coprime.coprime_dvd_right h2 hc
  refine ⟨hv, hc, ⟨2, by decide, by omega, ?_, ?_⟩, hf⟩
  · rw [hb.second]
    exact accepts _ _ hcop
  · rw [hb.second]
    exact gcd_gt_of_dvd (by decide : 1 < 2) hv (Nat.dvd_refl _) h2

theorem even_recurs {b : Nat → Nat} (hb : Rule b) : Recurs b 2 := by
  intro N
  apply Classical.byContradiction
  intro h
  have hnone : ∀ n ≥ N, ¬ 2 ∣ b n := fun n hn hd => h ⟨n, hn, hd⟩
  obtain ⟨B, hB⟩ := prefix_bound b N
  let v := 2 ^ (B + 1)
  have hl : B < v := by have := power_gt prime_two (B + 1); dsimp [v]; omega
  have hv : 0 < v := by omega
  have hv2 : 2 ∣ v := by
    simpa [v] using Nat.pow_dvd_pow 2 (show 1 ≤ B + 1 by omega)
  obtain ⟨M, hM⟩ := eventually_gt hb.injective v
  let n := max 3 (max N M)
  have hn : 3 ≤ n ∧ N ≤ n ∧ M ≤ n := by dsimp [n]; omega
  have hc : (b n).Coprime v := (coprime_prime prime_two (hnone n hn.2.1)).symm.pow_right _
  have he : EligibleWith link b n v :=
    even_eligible hb hn.1 hv hv2 hc (fun i _ _ hi => by
      by_cases hin : i < N
      · have := hB i hin
        omega
      · exact hnone i (by omega) (hi ▸ hv2))
  have hmin := (hb.choose n hn.1).2 _ he
  have := hM (n + 1) (by omega)
  omega

/-- If a prime had only finitely many multiples, an unused even multiple
of it would be eligible before all sufficiently late even outputs. -/
theorem every_prime_recurs {b : Nat → Nat} (hb : Rule b) {p : Nat} (hp : Prime p) :
    Recurs b p := by
  intro N
  apply Classical.byContradiction
  intro h
  have hnone : ∀ n ≥ N, ¬ p ∣ b n := fun n hn hd => h ⟨n, hn, hd⟩
  obtain ⟨B, hB⟩ := prefix_bound b N
  let v := 2 * p ^ (B + 1)
  have hl : B < v := by have := power_gt hp (B + 1); dsimp [v]; omega
  have hv : 0 < v := by omega
  have hvp : p ∣ v := by
    have hpw : p ∣ p ^ (B + 1) := by
      simpa using Nat.pow_dvd_pow p (show 1 ≤ B + 1 by omega)
    exact Nat.dvd_trans hpw (Nat.dvd_mul_left _ _)
  obtain ⟨M, hM⟩ := eventually_gt hb.injective v
  obtain ⟨j, hj, hj2⟩ := even_recurs hb (max (N + 1) (max 4 M))
  let n := j - 1
  have hn : 3 ≤ n ∧ n + 1 = j ∧ N ≤ n := by dsimp [n]; omega
  have hcop := hb.adjacent (show 0 < n by omega)
  rw [hn.2.1] at hcop
  have hn2 := not_dvd_of_coprime (by decide : 1 < 2) hcop.symm hj2
  have hn2' := (coprime_prime prime_two hn2).symm
  have hnp := (coprime_prime hp (hnone n hn.2.2)).symm
  have hc : (b n).Coprime v := hn2'.mul_right (hnp.pow_right _)
  have he : EligibleWith link b n v :=
    even_eligible hb hn.1 hv (Nat.dvd_mul_right _ _) hc (fun i _ _ hi => by
      by_cases hin : i < N
      · have := hB i hin
        omega
      · exact hnone i (by omega) (hi ▸ hvp))
  have hmin := (hb.choose n hn.1).2 _ he
  rw [hn.2.1] at hmin
  have := hM j (by omega)
  omega

/-- A prime power is eligible two steps after a sufficiently late
multiple of its base, with that multiple as the older witness. -/
theorem prime_power_occurs {b : Nat → Nat} (hb : Rule b) {p e : Nat}
    (hp : Prime p) (he : 0 < e) : ∃ i, 0 < i ∧ b i = p ^ e := by
  apply Classical.byContradiction
  intro h
  let v := p ^ e
  have hvp : p ∣ v := by
    simpa [v] using Nat.pow_dvd_pow p (show 1 ≤ e by omega)
  have hp0 := Nat.zero_lt_of_lt hp.1
  have hv : 0 < v := Nat.pow_pos hp0
  obtain ⟨N, hN⟩ := eventually_gt hb.injective v
  obtain ⟨n, hn, hnp⟩ := every_prime_recurs hb hp (max 3 N)
  have hpair := hb.adjacent (show 0 < n by omega)
  have hp' := not_dvd_of_coprime hp.1 hpair hnp
  have hc : (b (n + 1)).Coprime v := (coprime_prime hp hp').symm.pow_right _
  have hel : EligibleWith link b (n + 1) v :=
    ⟨hv, hc, ⟨n, by omega, by omega, accepts _ _ hpair.symm,
      gcd_gt_of_dvd hp.1 hv hnp hvp⟩, fun i hi _ hei => h ⟨i, hi, hei⟩⟩
  have hmin := (hb.choose (n + 1) (by omega)).2 _ hel
  have := hN (n + 1 + 1) (by omega)
  omega

theorem surjective_positive {b : Nat → Nat} (hb : Rule b) {v : Nat} (hv : 0 < v) :
    ∃ n, 0 < n ∧ b n = v := by
  apply Classical.byContradiction
  intro h
  have hv1 : 1 < v := by
    have hv' : v ≠ 1 := fun e => h ⟨1, by decide, hb.first.trans e.symm⟩
    omega
  obtain ⟨p, hp, hpv⟩ := prime_factor hv1
  obtain ⟨i, hi, hpi⟩ := prime_power_occurs hb (e := 1) hp (by decide)
  rw [Nat.pow_one] at hpi
  obtain ⟨q, hq, hqv⟩ := prime_factor (show 1 < v + 1 by omega)
  have hqn : ¬ q ∣ v := by
    intro hd
    have hone : q ∣ 1 := (Nat.dvd_add_iff_right hd).mpr hqv
    have := Nat.dvd_one.mp hone
    have := hq.1
    omega
  obtain ⟨N, hN⟩ := eventually_gt hb.injective v
  obtain ⟨B, hB⟩ := prefix_bound b (max 3 (max (i + 1) N))
  obtain ⟨j, _, hjq⟩ := prime_power_occurs hb (e := B + 1) hq (by omega)
  have hj : max 3 (max (i + 1) N) ≤ j := by
    apply Nat.le_of_not_gt
    intro h'
    have hle := hB j h'
    have := power_gt hq (B + 1)
    omega
  have hqv' := coprime_prime hq hqn
  have hcv : (b j).Coprime v := hjq ▸ hqv'.pow_left _
  have hci : (b j).Coprime (b i) := by
    rw [hpi]
    exact Nat.Coprime.coprime_dvd_right hpv hcv
  have hdiv : p ∣ b i := by simp [hpi]
  have he : EligibleWith link b j v :=
    ⟨hv, hcv, ⟨i, hi, by omega, accepts _ _ hci,
      gcd_gt_of_dvd hp.1 hv hdiv hpv⟩, fun k hk _ he => h ⟨k, hk, he⟩⟩
  have hmin := (hb.choose j (by omega)).2 v he
  have := hN (j + 1) (by omega)
  omega

/-- The complete Left to Solve permutation target for A374612. -/
theorem main :
    (∀ i j : Nat, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : Nat, 1 ≤ m → ∃ n : Nat, 1 ≤ n ∧ a n = m) := by
  exact ⟨fun _ _ _ _ he => follows_rule.injective he,
    fun _ hm => surjective_positive follows_rule hm⟩

#print axioms follows_rule
#print axioms unique_rule
#print axioms oeis_prefix
#print axioms main

end A374612
