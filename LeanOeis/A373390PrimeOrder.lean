import LeanOeis.A373860Surjectivity

namespace A373390

open A256224PrimePowers (Prime Recurs prime_factor coprime_prime power_gt eventually_gt)
open A373860Surjectivity (gcd_gt_of_dvd exists_minimum)

/-- Eligibility for the term after index `n`. The indexing starts at one. -/
def EligibleWith (link : Nat → Nat → Bool) (a : Nat → Nat) (n v : Nat) : Prop :=
  0 < v ∧ (a n).Coprime v ∧
    (∃ i, 0 < i ∧ i < n ∧ link (a n) (a i) = true ∧ 1 < (a i).gcd v) ∧
    ∀ i, 0 < i → i ≤ n → a i ≠ v

def anyLink (_current _earlier : Nat) : Bool := true

abbrev Eligible := EligibleWith anyLink

structure RuleWith (link : Nat → Nat → Bool) (a : Nat → Nat) : Prop where
  zero : a 0 = 0
  first : a 1 = 1
  second : a 2 = 2
  third : a 3 = 3
  choose : ∀ n, 3 ≤ n →
    EligibleWith link a n (a (n + 1)) ∧ ∀ v, EligibleWith link a n v → a (n + 1) ≤ v

abbrev Rule := RuleWith anyLink

theorem RuleWith.positive {link : Nat → Nat → Bool} {a : Nat → Nat} (ha : RuleWith link a) {i : Nat} (hi : 0 < i) :
    0 < a i := by
  by_cases h : i ≤ 3
  · have hc : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hc with rfl | rfl | rfl <;> simp [ha.first, ha.second, ha.third]
  · have he := (ha.choose (i - 1) (by omega)).1.1
    rwa [show i - 1 + 1 = i by omega] at he

theorem RuleWith.injective {link : Nat → Nat → Bool} {a : Nat → Nat} (ha : RuleWith link a) : Function.Injective a := by
  have separated : ∀ {i j}, i < j → a i ≠ a j := by
    intro i j hij he
    by_cases hi : i = 0
    · rw [hi, ha.zero] at he
      have := ha.positive (show 0 < j by omega)
      omega
    by_cases hj : j ≤ 3
    · have hc : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [ha.first, ha.second, ha.third] at he
    · have hf := (ha.choose (j - 1) (by omega)).1.2.2.2
      rw [show j - 1 + 1 = j by omega] at hf
      exact hf i (by omega) (by omega) he
  intro i j he
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (separated h he)
  · exact h
  · exact False.elim (separated h he.symm)

theorem RuleWith.adjacent {link : Nat → Nat → Bool} {a : Nat → Nat} (ha : RuleWith link a) {n : Nat} (hn : 0 < n) :
    (a n).Coprime (a (n + 1)) := by
  by_cases h : 3 ≤ n
  · exact (ha.choose n h).1.2.1
  · have hc : n = 1 ∨ n = 2 := by omega
    rcases hc with rfl | rfl
    · rw [ha.first, show a (1 + 1) = 2 from ha.second]
      decide
    · rw [ha.second, show a (2 + 1) = 3 from ha.third]
      decide

theorem prime_two : Prime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hz : d ≠ 0 := by intro he; simp [he] at hd
  omega

private theorem prime_not_dvd_one {p : Nat} (hp : Prime p) : ¬ p ∣ 1 := by
  intro h
  have := Nat.dvd_one.mp h
  have := hp.1
  omega

theorem not_dvd_of_coprime {p x y : Nat} (hp : 1 < p)
    (hc : x.Coprime y) (hx : p ∣ x) : ¬ p ∣ y := by
  intro hy
  have := Nat.gcd_eq_one_iff.mp hc.gcd_eq_one p hx hy
  omega

private theorem prime_link {p x : Nat} (hp : Prime p) (hx : 1 < x.gcd p) :
    p ∣ x := by
  rcases hp.2 _ (Nat.gcd_dvd_right x p) with h | h
  · omega
  · rw [← h]
    exact Nat.gcd_dvd_left x p

theorem prefix_bound (a : Nat → Nat) (length : Nat) :
    ∃ B, ∀ n < length, a n ≤ B := by
  induction length with
  | zero => exact ⟨0, fun n hn => False.elim (Nat.not_lt_zero n hn)⟩
  | succ length ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (a length), fun n hn => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | rfl
    · exact Nat.le_trans (hB n h) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

/-- Every prime already seen as a divisor must recur arbitrarily late. -/
theorem divisor_recurs {a : Nat → Nat} (ha : Rule a) {p i : Nat}
    (hp : Prime p) (hi : 0 < i) (hd : p ∣ a i) : Recurs a p := by
  intro N
  apply Classical.byContradiction
  intro hN
  have hnone : ∀ n ≥ N, ¬ p ∣ a n := fun n hn hd => hN ⟨n, hn, hd⟩
  obtain ⟨B, hB⟩ := prefix_bound a N
  let v := p ^ (B + 1)
  have hlarge : B < v := by have := power_gt hp (B + 1); dsimp [v]; omega
  have hv : 0 < v := by omega
  have hvp : p ∣ v := by
    dsimp [v]
    simpa using Nat.pow_dvd_pow p (show 1 ≤ B + 1 by omega)
  obtain ⟨M, hM⟩ := eventually_gt ha.injective v
  let n := max (max N M) (i + 3)
  have hn : 3 ≤ n ∧ i < n ∧ N ≤ n ∧ M ≤ n := by dsimp [n]; omega
  have he : Eligible a n v := by
    refine ⟨hv, (coprime_prime hp (hnone n hn.2.2.1)).symm.pow_right _, ?_, ?_⟩
    · exact ⟨i, hi, hn.2.1, rfl, gcd_gt_of_dvd hp.1 hv hd hvp⟩
    · intro j _ _ hj
      by_cases hjN : j < N
      · have := hB j hjN
        omega
      · exact hnone j (by omega) (hj ▸ hvp)
  have ht := (ha.choose n hn.1).2 v he
  have ht' := hM (n + 1) (by omega)
  omega

/-- All primes appear as divisors, by considering late even outputs. -/
theorem every_prime_divides {a : Nat → Nat} (ha : Rule a) {p : Nat} (hp : Prime p) :
    ∃ i, 0 < i ∧ p ∣ a i := by
  apply Classical.byContradiction
  intro hmissing
  have h : ∀ i, 0 < i → ¬ p ∣ a i := fun i hi hd => hmissing ⟨i, hi, hd⟩
  have htwo : 2 ∣ a 2 := by simp [ha.second]
  obtain ⟨N, hN⟩ := eventually_gt ha.injective (2 * p)
  obtain ⟨j, hj, hj2⟩ := divisor_recurs ha prime_two (by decide) htwo (max 4 N)
  let n := j - 1
  have hn : 3 ≤ n ∧ n + 1 = j := by dsimp [n]; omega
  have hc := ha.adjacent (show 0 < n by omega)
  rw [hn.2] at hc
  have htwo' := not_dvd_of_coprime (by decide : 1 < 2) hc.symm hj2
  have hv : 0 < 2 * p := by have := hp.1; omega
  have he : Eligible a n (2 * p) := by
    refine ⟨hv, (coprime_prime prime_two htwo').symm.mul_right
      (coprime_prime hp (h n (by omega))).symm, ?_, ?_⟩
    · exact ⟨2, by decide, by omega, rfl,
        gcd_gt_of_dvd (by decide : 1 < 2) hv htwo (Nat.dvd_mul_right 2 p)⟩
    · intro i hi _ hi'
      exact h i hi (hi' ▸ Nat.dvd_mul_left p 2)
  have hleast := (ha.choose n hn.1).2 _ he
  rw [hn.2] at hleast
  have := hN j (by omega)
  omega

theorem every_prime_occurs {a : Nat → Nat} (ha : Rule a) {p : Nat} (hp : Prime p) :
    ∃ j, 0 < j ∧ a j = p := by
  apply Classical.byContradiction
  intro hmissing
  have h : ∀ i, 0 < i → a i ≠ p := fun i hi he => hmissing ⟨i, hi, he⟩
  obtain ⟨i, hi, hd⟩ := every_prime_divides ha hp
  obtain ⟨N, hN⟩ := eventually_gt ha.injective p
  obtain ⟨n, hn, hn'⟩ := divisor_recurs ha hp hi hd (max 3 N)
  have hc := ha.adjacent (show 0 < n by omega)
  have hfree := not_dvd_of_coprime hp.1 hc hn'
  have he : Eligible a (n + 1) p :=
    ⟨Nat.zero_lt_of_lt hp.1, (coprime_prime hp hfree).symm,
      ⟨n, by omega, by omega, rfl,
        gcd_gt_of_dvd hp.1 (Nat.zero_lt_of_lt hp.1) hn' (Nat.dvd_refl _)⟩,
      fun j hj _ => h j hj⟩
  have := (ha.choose (n + 1) (by omega)).2 p he
  have := hN (n + 1 + 1) (by omega)
  omega

/-- At the first occurrence of a factor `q`, every smaller prime has
already occurred as a factor. Replacing one factor `q` by a missing
smaller prime preserves a link through a different prime. -/
theorem smaller_factor_first {a : Nat → Nat} (ha : Rule a) {p q j : Nat}
    (hp : Prime p) (hq : Prime q) (hpq : p < q)
    (hj : 0 < j) (hjq : q ∣ a j) : ∃ i, 0 < i ∧ i < j ∧ p ∣ a i := by
  obtain ⟨k, ⟨hk, hkq⟩, hfirst⟩ :=
    exists_minimum (fun k => 0 < k ∧ q ∣ a k) ⟨j, hj, hjq⟩
  have hkj : k ≤ j := by
    apply Nat.le_of_not_gt
    intro h
    exact hfirst j h ⟨hj, hjq⟩
  suffices ∃ i, 0 < i ∧ i < k ∧ p ∣ a i by
    obtain ⟨i, hi, hik, hip⟩ := this
    exact ⟨i, hi, by omega, hip⟩
  by_cases h : k ≤ 3
  · have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    have hpg := hp.1
    rcases hcases with rfl | rfl | rfl
    · exact False.elim (prime_not_dvd_one hq (ha.first ▸ hkq))
    · have hle := Nat.le_of_dvd (by decide : 0 < 2) (ha.second ▸ hkq)
      omega
    · have hle := Nat.le_of_dvd (by decide : 0 < 3) (ha.third ▸ hkq)
      have hp2 : p = 2 := by omega
      exact ⟨2, by decide, by decide, by simp [hp2, ha.second]⟩
  apply Classical.byContradiction
  intro hnone
  have hmissing : ∀ i, 0 < i → i < k → ¬ p ∣ a i :=
    fun i hi hik hd => hnone ⟨i, hi, hik, hd⟩
  let n := k - 1
  have hn : 3 ≤ n ∧ n + 1 = k := by dsimp [n]; omega
  have hsel := ha.choose n hn.1
  rw [hn.2] at hsel
  obtain ⟨i, hi, hin, _, hg⟩ := hsel.1.2.2.1
  obtain ⟨r, hr, hrg⟩ := prime_factor hg
  have hri := Nat.dvd_trans hrg (Nat.gcd_dvd_left (a i) (a k))
  have hrk := Nat.dvd_trans hrg (Nat.gcd_dvd_right (a i) (a k))
  have hrq : ¬ r ∣ q := by
    intro hdiv
    rcases hq.2 r hdiv with h1 | rfl
    · have := hr.1
      omega
    · exact hfirst i (by omega) ⟨hi, hri⟩
  obtain ⟨u, hu⟩ := hkq
  have hua : u ∣ a k := hu ▸ Nat.dvd_mul_left u q
  have hru : r ∣ u := (coprime_prime hr hrq).dvd_of_dvd_mul_left (hu ▸ hrk)
  have hu' : 0 < u := Nat.pos_of_ne_zero fun hz => by
    have := ha.positive hk
    simp [hu, hz] at this
  have hvp : 0 < p * u := Nat.mul_pos (Nat.zero_lt_of_lt hp.1) hu'
  have hpe : ¬ p ∣ a n := hmissing n (by omega) (by omega)
  have hv : Eligible a n (p * u) := by
    refine ⟨hvp, (coprime_prime hp hpe).symm.mul_right
      (Nat.Coprime.coprime_dvd_right hua hsel.1.2.1), ?_, ?_⟩
    · exact ⟨i, hi, hin, rfl, gcd_gt_of_dvd hr.1 hvp hri
        (Nat.dvd_trans hru (Nat.dvd_mul_left u p))⟩
    · intro l hl hln he
      exact hmissing l hl (by omega) (he ▸ Nat.dvd_mul_right p u)
  have hmin := hsel.2 _ hv
  have hlt := Nat.mul_lt_mul_of_pos_right hpq hu'
  rw [← hu] at hlt
  omega

theorem prior_factor {a : Nat → Nat} (ha : Rule a) {p j : Nat}
    (hp : Prime p) (hp3 : 3 < p) (hj : 0 < j) (he : a j = p) :
    ∃ i, 0 < i ∧ i + 1 < j ∧ p ∣ a i := by
  have hj4 : 4 ≤ j := by
    apply Nat.le_of_not_gt
    intro h
    have hc : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hc with rfl | rfl | rfl <;> simp [ha.first, ha.second, ha.third] at he <;> omega
  let n := j - 1
  have hn : 3 ≤ n ∧ n + 1 = j := by dsimp [n]; omega
  have hs := (ha.choose n hn.1).1.2.2.1
  rw [hn.2, he] at hs
  obtain ⟨i, hi, hi', _, hg⟩ := hs
  exact ⟨i, hi, by omega, prime_link hp hg⟩

private theorem no_earlier_pair {a : Nat → Nat} (ha : Rule a) {p i k j : Nat}
    (hp : Prime p) (hp3 : 3 < p) (hj : a j = p)
    (hi : 0 < i) (hik : i < k) (hkj : k < j) (hpi : p ∣ a i) (hpk : p ∣ a k) : False := by
  have hk4 : 4 ≤ k := by
    have hle := Nat.le_of_dvd (ha.positive (show 0 < k by omega)) hpk
    apply Nat.le_of_not_gt
    intro h
    have hc : k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl <;> simp [ha.second, ha.third] at hle <;> omega
  let n := k - 1
  have hn : 3 ≤ n ∧ n + 1 = k := by dsimp [n]; omega
  have hs := ha.choose n hn.1
  rw [hn.2] at hs
  have hfree := not_dvd_of_coprime hp.1 hs.1.2.1.symm hpk
  have hin : i < n := by
    apply Nat.lt_of_not_ge
    intro h
    have he : i = n := by omega
    exact hfree (he ▸ hpi)
  have he : Eligible a n p :=
    ⟨Nat.zero_lt_of_lt hp.1, (coprime_prime hp hfree).symm,
      ⟨i, hi, hin, rfl, gcd_gt_of_dvd hp.1 (Nat.zero_lt_of_lt hp.1) hpi (Nat.dvd_refl _)⟩,
      fun l _ hl he => by have := ha.injective (he.trans hj.symm); omega⟩
  have hmin := hs.2 p he
  have hle := Nat.le_of_dvd (ha.positive (show 0 < k by omega)) hpk
  have he' := ha.injective ((Nat.le_antisymm hmin hle).trans hj.symm)
  omega

theorem unique_prior_factor {a : Nat → Nat} (ha : Rule a) {p j : Nat}
    (hp : Prime p) (hp3 : 3 < p) (hj : 0 < j) (he : a j = p) :
    ∃ i, (0 < i ∧ i < j ∧ p ∣ a i) ∧
      ∀ k, (0 < k ∧ k < j ∧ p ∣ a k) → k = i := by
  obtain ⟨i, hi, hij, hpi⟩ := prior_factor ha hp hp3 hj he
  refine ⟨i, ⟨hi, by omega, hpi⟩, fun k ⟨hk, hkj, hpk⟩ => ?_⟩
  rcases Nat.lt_trichotomy k i with h | h | h
  · exact False.elim (no_earlier_pair ha hp hp3 he hk h (by omega) hpk hpi)
  · exact h
  · exact False.elim (no_earlier_pair ha hp hp3 he hi h hkj hpi hpk)

/-- A larger prime cannot appear first. Its own prior factor supplies a
still earlier occurrence of the smaller factor, so the smaller prime
would be eligible unless its factor had already occurred twice. -/
theorem prime_value_order {a : Nat → Nat} (ha : Rule a) {p q i j : Nat}
    (hp : Prime p) (hq : Prime q) (hpq : p < q) (_hi : 0 < i) (hj : 0 < j)
    (hpi : a i = p) (hqj : a j = q) : i < j := by
  have hpgt := hp.1
  have hneq : i ≠ j := by intro h; rw [h, hqj] at hpi; omega
  by_cases hsmall : p ≤ 3
  · have hp' : p = 2 ∨ p = 3 := by omega
    rcases hp' with rfl | rfl
    · have hi' := ha.injective (hpi.trans ha.second.symm)
      have hj' : j ≠ 1 := by intro h; rw [h, ha.first] at hqj; omega
      omega
    · have hi' := ha.injective (hpi.trans ha.third.symm)
      have hj' : j ≠ 1 := by intro h; rw [h, ha.first] at hqj; omega
      have hj'' : j ≠ 2 := by intro h; rw [h, ha.second] at hqj; omega
      omega
  apply Nat.lt_of_not_ge
  intro hnlt
  have hq3 : 3 < q := by omega
  obtain ⟨k, hk, hkj, hkq⟩ := prior_factor ha hq hq3 hj hqj
  obtain ⟨l, hl, hlk, hlp⟩ := smaller_factor_first ha hp hq hpq hk hkq
  let n := j - 1
  have hn : 3 ≤ n ∧ n + 1 = j := by
    have hle : 4 ≤ j := by
      apply Nat.le_of_not_gt
      intro h
      have hc : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hc with rfl | rfl | rfl <;> simp [ha.first, ha.second, ha.third] at hqj <;> omega
    dsimp [n]
    omega
  have hfree : ¬ p ∣ a n := by
    intro hd
    exact no_earlier_pair ha hp (by omega) hpi hl (by omega) (by omega) hlp hd
  have he : Eligible a n p :=
    ⟨Nat.zero_lt_of_lt hpgt, (coprime_prime hp hfree).symm,
      ⟨l, hl, by omega, rfl, gcd_gt_of_dvd hpgt (Nat.zero_lt_of_lt hpgt) hlp (Nat.dvd_refl _)⟩,
      fun b _ hb h => by have := ha.injective (h.trans hpi.symm); omega⟩
  have hmin := (ha.choose n hn.1).2 p he
  rw [hn.2, hqj] at hmin
  omega

end A373390
