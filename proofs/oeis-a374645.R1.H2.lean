import OMAReductions.R_oeis_a374645_R1

/-! Surjectivity for the positive-index greedy sequence A374645. -/

namespace A256224PrimePowers

/-- Primality with its elementary divisor characterization. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def Recurs (a : Nat → Nat) (p : Nat) : Prop := ∀ N, ∃ n ≥ N, p ∣ a n

theorem prime_factor {n : Nat} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl _⟩
    · have he : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        by_cases hs : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
        · exact hs
        · refine False.elim (hp ⟨hn, ?_⟩)
          intro d hd
          by_cases hd1 : d = 1
          · exact Or.inl hd1
          · by_cases hdn : d = n
            · exact Or.inr hdn
            · exact False.elim (hs ⟨d, hd, hd1, hdn⟩)
      obtain ⟨d, hd, hd1, hdn⟩ := he
      have hdle := Nat.le_of_dvd (show 0 < n by omega) hd
      have hd0 : d ≠ 0 := by
        intro he
        simp [he] at hd
        omega
      obtain ⟨p, hpr, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hpr, Nat.dvd_trans hpd hd⟩

theorem coprime_prime {p n : Nat} (hp : Prime p) (h : ¬ p ∣ n) :
    p.Coprime n := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd hn
  rcases hp.2 d hd with rfl | rfl
  · rfl
  · exact False.elim (h hn)

theorem power_gt {p : Nat} (hp : Prime p) (e : Nat) : e < p ^ e := by
  have ht := hp.1
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ]
    have hm := Nat.mul_le_mul_left (p ^ e) (show 2 ≤ p by omega)
    omega

theorem eventually_gt {a : Nat → Nat} (ha : Function.Injective a) (B : Nat) :
    ∃ N, ∀ n ≥ N, B < a n := by
  induction B with
  | zero =>
    by_cases h : ∃ i, a i = 0
    · obtain ⟨i, hi⟩ := h
      refine ⟨i + 1, fun n hn => ?_⟩
      by_cases he : a n = 0
      · have := ha (he.trans hi.symm)
        omega
      · omega
    · exact ⟨0, fun n _ => by have hn : a n ≠ 0 := fun he => h ⟨n, he⟩; omega⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ i, a i = B + 1
    · obtain ⟨i, hi⟩ := h
      refine ⟨max N (i + 1), fun n hn => ?_⟩
      have hl := hN n (by omega)
      by_cases he : a n = B + 1
      · have := ha (he.trans hi.symm)
        omega
      · omega
    · refine ⟨N, fun n hn => ?_⟩
      have hl := hN n hn
      have hne : a n ≠ B + 1 := fun he => h ⟨n, he⟩
      omega

end A256224PrimePowers

namespace A373860Surjectivity

theorem gcd_gt_of_dvd {r v p : Nat} (hp : 1 < p) (hv : 0 < v) (hr : p ∣ r) (hd : p ∣ v) :
    1 < r.gcd v :=
  Nat.lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right r hv) (Nat.dvd_gcd hr hd))

end A373860Surjectivity

namespace A373390

open A256224PrimePowers (Prime)

/-- Eligibility for the term after index `n`. The indexing starts at one. -/
def EligibleWith (link : Nat → Nat → Bool) (a : Nat → Nat) (n v : Nat) : Prop :=
  0 < v ∧ (a n).Coprime v ∧
    (∃ i, 0 < i ∧ i < n ∧ link (a n) (a i) = true ∧ 1 < (a i).gcd v) ∧
    ∀ i, 0 < i → i ≤ n → a i ≠ v

theorem prime_two : Prime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hz : d ≠ 0 := by intro he; simp [he] at hd
  omega

theorem not_dvd_of_coprime {p x y : Nat} (hp : 1 < p)
    (hc : x.Coprime y) (hx : p ∣ x) : ¬ p ∣ y := by
  intro hy
  have := Nat.gcd_eq_one_iff.mp hc.gcd_eq_one p hx hy
  omega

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

end A373390

namespace A374645

open A256224PrimePowers (Prime Recurs prime_factor coprime_prime power_gt eventually_gt)
open A373860Surjectivity (gcd_gt_of_dvd)
open A373390 (EligibleWith prefix_bound prime_two not_dvd_of_coprime)

def linkedWitness (x w : Nat) : Bool := decide (1 < x.gcd w)

abbrev Eligible := EligibleWith linkedWitness

/-- The greedy rule on positive indices. The index zero is auxiliary. -/
structure Rule (a : Nat → Nat) : Prop where
  zero : a 0 = 0
  first : a 1 = 1
  second : a 2 = 6
  third : a 3 = 2
  choose : ∀ n, 3 ≤ n → Eligible a n (a (n + 1)) ∧ ∀ v, Eligible a n v → a (n + 1) ≤ v

theorem Rule.positive {a : Nat → Nat} (ha : Rule a) {i : Nat} (hi : 0 < i) : 0 < a i := by
  by_cases h : i ≤ 3
  · have hc : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hc with rfl | rfl | rfl <;> simp [ha.first, ha.second, ha.third]
  · have he := (ha.choose (i - 1) (by omega)).1.1
    rwa [show i - 1 + 1 = i by omega] at he

theorem Rule.injective {a : Nat → Nat} (ha : Rule a) : Function.Injective a := by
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

theorem Rule.adjacent {a : Nat → Nat} (ha : Rule a) {n : Nat} (hn : 3 ≤ n) :
    (a n).Coprime (a (n + 1)) := (ha.choose n hn).1.2.1

theorem prime_three : Prime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
  have hz : d ≠ 0 := by intro he; simp [he] at hd
  have htwo : d ≠ 2 := by intro he; subst d; exact (by decide : ¬ 2 ∣ 3) hd
  omega

private theorem prime_dvd_prime {p q : Nat} (hp : Prime p) (hq : Prime q) (hd : p ∣ q) :
    p = q := by
  rcases hq.2 p hd with h | h
  · have := hp.1
    omega
  · exact h

private theorem prime_coprime {p q : Nat} (hp : Prime p) (hq : Prime q) (hne : p ≠ q) :
    p.Coprime q := coprime_prime hp (fun h => hne (prime_dvd_prime hp hq h))

private theorem dvd_power {p e : Nat} (he : 0 < e) : p ∣ p ^ e := by
  simpa using Nat.pow_dvd_pow p (show 1 ≤ e from he)

private theorem prime_dvd_power {p q e : Nat} (hp : Prime p) (hq : Prime q)
    (hd : p ∣ q ^ e) : p = q := by
  by_cases h : p = q
  · exact h
  have hc := (prime_coprime hp hq h).pow_right e
  exact False.elim (not_dvd_of_coprime hp.1 hc (Nat.dvd_refl _) hd)

private theorem eventual_none {a : Nat → Nat} {p : Nat} (h : ¬ Recurs a p) :
    ∃ N, ∀ n ≥ N, ¬ p ∣ a n := by
  apply Classical.byContradiction
  intro h'
  exact h (fun N => Classical.byContradiction (fun hN =>
    h' ⟨N, fun n hn hd => hN ⟨n, hn, hd⟩⟩))

private theorem eventual_large_factors {a : Nat → Nat}
    (h : ∀ p, Prime p → ¬ Recurs a p) (B : Nat) :
    ∃ N, ∀ n ≥ N, ∀ p, Prime p → p ≤ B → ¬ p ∣ a n := by
  induction B with
  | zero =>
    exact ⟨0, fun _ _ _ hp hle => False.elim (by have := hp.1; omega)⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hp : Prime (B + 1)
    · obtain ⟨M, hM⟩ := eventual_none (h _ hp)
      refine ⟨max N M, fun n hn p hpr hle => ?_⟩
      by_cases he : p = B + 1
      · exact he.symm ▸ hM n (by omega)
      · exact hN n (by omega) p hpr (by omega)
    · refine ⟨N, fun n hn p hpr hle => hN n hn p hpr ?_⟩
      have hne : p ≠ B + 1 := fun he => hp (he ▸ hpr)
      omega

private theorem shared_prime {x y : Nat} (h : 1 < x.gcd y) :
    ∃ p, Prime p ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p, hp, hd⟩ := prime_factor h
  exact ⟨p, hp, Nat.dvd_trans hd (Nat.gcd_dvd_left _ _),
    Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)⟩

/-- Two distinct primes share a term of the generated sequence. -/
def Linked (a : Nat → Nat) (p q : Nat) : Prop :=
  p ≠ q ∧ ∃ i, 0 < i ∧ p ∣ a i ∧ q ∣ a i

theorem Linked.symm {a : Nat → Nat} {p q : Nat} (h : Linked a p q) : Linked a q p := by
  obtain ⟨hne, i, hi, hp, hq⟩ := h
  exact ⟨hne.symm, i, hi, hq, hp⟩

theorem seed_edge {a : Nat → Nat} (ha : Rule a) : Linked a 2 3 :=
  ⟨by decide, 2, by decide, by rw [ha.second]; decide, by rw [ha.second]; decide⟩

/-- Every factor is connected to the primes in the seeds. Its first
appearance shares the chosen term with a prime from an older witness. -/
theorem propagate {a : Nat → Nat} (ha : Rule a) (P : Nat → Prop) (h2 : P 2)
    (step : ∀ p q, Prime p → Prime q → Linked a p q → P p → P q) :
    ∀ i p, 0 < i → Prime p → p ∣ a i → P p := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro q hi hq hqd
    by_cases hsmall : i ≤ 3
    · have hc : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hc with rfl | rfl | rfl
      · rw [ha.first] at hqd
        have h := Nat.dvd_one.mp hqd
        have := hq.1
        omega
      · rw [ha.second, show 6 = 2 * 3 by decide] at hqd
        by_cases h : q = 2
        · exact h.symm ▸ h2
        · have hcop := prime_coprime hq prime_two h
          have he := prime_dvd_prime hq prime_three (hcop.dvd_of_dvd_mul_left hqd)
          subst q
          exact step 2 3 prime_two prime_three (seed_edge ha) h2
      · rw [ha.third] at hqd
        exact (prime_dvd_prime hq prime_two hqd).symm ▸ h2
    · let n := i - 1
      have hn : 3 ≤ n ∧ n + 1 = i := by dsimp [n]; omega
      have hchoice := (ha.choose n hn.1).1.2.2.1
      rw [hn.2] at hchoice
      obtain ⟨w, hw, hwi, _, hg⟩ := hchoice
      obtain ⟨p, hp, hpw, hpi⟩ := shared_prime hg
      have hP := ih w (by omega) p hw hp hpw
      by_cases h : p = q
      · exact h ▸ hP
      · exact step p q hp hq ⟨h, i, hi, hpi, hqd⟩ hP

private theorem linked_eligible {a : Nat → Nat} {p q i n v : Nat}
    (hp : Prime p) (hq : Prime q) (hi : 0 < i) (hin : i < n) (hqi : q ∣ a i)
    (hpi : p ∣ a i) (hqn : q ∣ a n) (hna : 0 < a n) (hvp : p ∣ v)
    (hv : 0 < v) (hc : (a n).Coprime v)
    (hf : ∀ j, 0 < j → j ≤ n → a j ≠ v) :
    Eligible a n v :=
  ⟨hv, hc, ⟨i, hi, hin,
    decide_eq_true (by
      rw [Nat.gcd_comm]
      exact gcd_gt_of_dvd hq.1 hna hqi hqn),
    gcd_gt_of_dvd hp.1 hv hpi hvp⟩, hf⟩

/-- An edge transfers recurrence of a prime divisor to the other endpoint. -/
theorem recurrence_across {a : Nat → Nat} (ha : Rule a) {p q : Nat}
    (hp : Prime p) (hq : Prime q) (h : Linked a q p) (hrec : Recurs a q) : Recurs a p := by
  apply Classical.byContradiction
  intro hmissing
  obtain ⟨N, hN⟩ := eventual_none hmissing
  obtain ⟨B, hB⟩ := prefix_bound a N
  obtain ⟨_, i, hi, hqi, hpi⟩ := h
  let v := p ^ (B + 1)
  have hvB : B < v := by have := power_gt hp (B + 1); dsimp [v]; omega
  have hvp : p ∣ v := dvd_power (by omega : 0 < B + 1)
  have hv : 0 < v := by omega
  obtain ⟨M, hM⟩ := eventually_gt ha.injective v
  obtain ⟨n, hn, hqn⟩ := hrec (max (max N M) (i + 3))
  have hpf := hN n (by omega)
  have hc : (a n).Coprime v := (coprime_prime hp hpf).symm.pow_right _
  have he := linked_eligible hp hq hi (show i < n by omega) hqi hpi hqn
    (ha.positive (by omega)) hvp hv hc
    (fun j _ _ hj => by
      by_cases hjN : j < N
      · have := hB j hjN
        omega
      · exact hN j (by omega) (hj ▸ hvp))
  have hs := (ha.choose n (by omega)).2 _ he
  have := hM (n + 1) (by omega)
  omega

/-- If divisors all stopped recurring, large terms would all be fresh
odd primes, which cannot share a factor with any earlier term. -/
theorem some_recurrent {a : Nat → Nat} (ha : Rule a) : ∃ p, Prime p ∧ Recurs a p := by
  apply Classical.byContradiction
  intro hnone
  have hn (p : Nat) (hp : Prime p) : ¬ Recurs a p := fun h => hnone ⟨p, hp, h⟩
  obtain ⟨N, hN⟩ := eventual_none (hn 2 prime_two)
  obtain ⟨B, hB⟩ := prefix_bound a N
  obtain ⟨M, hM⟩ := eventual_large_factors hn (max B 2)
  let K := max (max (N + 1) M) 4
  have tail_prime (j : Nat) (hj : K ≤ j) : Prime (a j) := by
    let n := j - 1
    have hn : 3 ≤ n ∧ n + 1 = j := by dsimp [n, K] at *; omega
    have hchoice := ha.choose n hn.1
    rw [hn.2] at hchoice
    obtain ⟨w, hw, hwn, hwc, hg⟩ := hchoice.1.2.2.1
    obtain ⟨p, hp, hpw, hpj⟩ := shared_prime hg
    have hbig : max B 2 < p := Nat.lt_of_not_ge (fun h => hM j (by dsimp [K] at hj; omega) p hp h hpj)
    have h2n : ¬ 2 ∣ a n := hN n (by dsimp [K] at hj; omega)
    have hp0 := Nat.zero_lt_of_lt hp.1
    have hv : 0 < 2 * p := by omega
    have hpn := not_dvd_of_coprime hp.1 hchoice.1.2.1.symm hpj
    have hc := (coprime_prime prime_two h2n).symm.mul_right (coprime_prime hp hpn).symm
    have he : Eligible a n (2 * p) :=
      ⟨hv, hc, ⟨w, hw, hwn, hwc, gcd_gt_of_dvd hp.1 hv hpw (Nat.dvd_mul_left _ _)⟩,
        fun i _ _ hi => by
          by_cases hiN : i < N
          · have := hB i hiN
            omega
          · exact hN i (by omega) (hi ▸ Nat.dvd_mul_right 2 p)⟩
    have hle := hchoice.2 _ he
    obtain ⟨k, hke⟩ := hpj
    have hk : k ≤ 2 := by
      apply Nat.le_of_not_gt
      intro hh
      have hm := Nat.mul_lt_mul_of_pos_left hh hp0
      rw [← hke, Nat.mul_comm p 2] at hm
      omega
    have hk0 : k ≠ 0 := by
      intro he
      have := ha.positive (show 0 < j by omega)
      simp [hke, he] at this
    have hk2 : k ≠ 2 := by
      intro he
      exact hN j (by dsimp [K] at hj; omega) (by rw [hke, he]; exact Nat.dvd_mul_left 2 p)
    have hk1 : k = 1 := by omega
    simpa [hke, hk1] using hp
  obtain ⟨C, hC⟩ := prefix_bound a K
  obtain ⟨L, hL⟩ := eventually_gt ha.injective C
  let j := max K L + 1
  have hj : K ≤ j ∧ L ≤ j := by dsimp [j]; omega
  let n := j - 1
  have hnj : 3 ≤ n ∧ n + 1 = j := by dsimp [n, j, K]; omega
  obtain ⟨w, hw, hwn, _, hg⟩ := (ha.choose n hnj.1).1.2.2.1
  rw [hnj.2] at hg
  obtain ⟨p, hp, hpw, hpj⟩ := shared_prime hg
  have he := prime_dvd_prime hp (tail_prime j hj.1) hpj
  rw [he] at hpw
  by_cases hwK : K ≤ w
  · have he' := prime_dvd_prime (tail_prime j hj.1) (tail_prime w hwK) hpw
    have := ha.injective he'
    omega
  · have hwb := hC w (by omega)
    have hlow := Nat.le_of_dvd (ha.positive hw) hpw
    have := hL j hj.2
    omega


theorem two_recurs {a : Nat → Nat} (ha : Rule a) : Recurs a 2 := by
  apply Classical.byContradiction
  intro h2
  obtain ⟨p, hp, hr⟩ := some_recurrent ha
  obtain ⟨i, hi, hd⟩ := hr 1
  have hh := propagate ha (fun p => ¬ Recurs a p) h2
    (fun p q hp hq hl hnp hq' => hnp (recurrence_across ha hp hq hl.symm hq'))
    i p (by omega) hp hd
  exact hh hr

private def Both (v : Nat) : Prop := 2 ∣ v ∧ 3 ∣ v

private def Accompanies (a : Nat → Nat) (p : Nat) : Prop :=
  ∃ N, ∀ i ≥ N, p ∣ a i → Both (a i)

private def OmitsPower (a : Nat → Nat) (p : Nat) : Prop :=
  ∃ e, 0 < e ∧ ∀ i, 0 < i → a i ≠ p ^ e

private theorem not_both_power {p e : Nat} (hp : Prime p) : ¬ Both (p ^ e) := by
  rintro ⟨h2, h3⟩
  have he := prime_dvd_power prime_two hp h2
  have he' := prime_dvd_power prime_three hp h3
  omega

private theorem omits_of_accompanies {a : Nat → Nat} {p : Nat} (hp : Prime p)
    (h : Accompanies a p) : OmitsPower a p := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨B, hB⟩ := prefix_bound a N
  have hlarge := power_gt hp (B + 1)
  refine ⟨B + 1, by omega, fun j _ he => ?_⟩
  by_cases hj : j < N
  · have := hB j hj
    omega
  · have hd : p ∣ a j := he ▸ (dvd_power (by omega : 0 < B + 1))
    exact not_both_power hp (he ▸ hN j (by omega) hd)

private theorem accompanies_across {a : Nat → Nat} (ha : Rule a) {p q : Nat}
    (hp : Prime p) (hq : Prime q) (hl : Linked a p q)
    (h : Accompanies a p) : Accompanies a q := by
  obtain ⟨e, he, hmiss⟩ := omits_of_accompanies hp h
  obtain ⟨N, hN⟩ := h
  obtain ⟨_, i, hi, hpi, hqi⟩ := hl
  let v := p ^ e
  have hv : 0 < v := Nat.pow_pos (Nat.zero_lt_of_lt hp.1)
  obtain ⟨M, hM⟩ := eventually_gt ha.injective v
  refine ⟨max (max N M) (i + 3), fun n hn hqn => Classical.byContradiction (fun hboth => ?_)⟩
  have hpf : ¬ p ∣ a n := fun hd => hboth (hN n (by omega) hd)
  have hc : (a n).Coprime v := (coprime_prime hp hpf).symm.pow_right _
  have he' := linked_eligible hp hq hi (show i < n by omega) hqi hpi hqn
    (ha.positive (by omega)) (dvd_power he) hv hc (fun j hj _ => hmiss j hj)
  have hle := (ha.choose n (by omega)).2 _ he'
  have hl' := hM (n + 1) (by omega)
  omega

private theorem bounded_unused_powers {a : Nat → Nat}
    (hall : ∀ p, Prime p → OmitsPower a p) (B : Nat) :
    ∃ C, ∀ p, Prime p → p ≤ B →
      ∃ e, 0 < e ∧ p ^ e ≤ C ∧ ∀ i, 0 < i → a i ≠ p ^ e := by
  induction B with
  | zero => exact ⟨0, fun _ hp hb => False.elim (by have := hp.1; omega)⟩
  | succ B ih =>
    obtain ⟨C, hC⟩ := ih
    by_cases hprime : Prime (B + 1)
    · obtain ⟨e, he, hm⟩ := hall _ hprime
      refine ⟨max C ((B + 1) ^ e), fun p hp hpB => ?_⟩
      by_cases heq : p = B + 1
      · subst p
        exact ⟨e, he, Nat.le_max_right _ _, hm⟩
      · obtain ⟨f, hf, hle, hm'⟩ := hC p hp (by omega)
        exact ⟨f, hf, Nat.le_trans hle (Nat.le_max_left _ _), hm'⟩
    · refine ⟨C, fun p hp hpB => hC p hp ?_⟩
      have hne : p ≠ B + 1 := fun h => hprime (h ▸ hp)
      omega

private def Exclusive (v : Nat) : Prop := (2 ∣ v ∧ ¬ 3 ∣ v) ∨ (3 ∣ v ∧ ¬ 2 ∣ v)

/-- Arbitrarily late terms are divisible by exactly one of 2 and 3.
If these primes always travelled together, every fixed factor would
eventually be carried by their joint multiples. Such a multiple would
then have a smaller eligible prime power or a smaller exclusive double. -/
theorem exclusive_infinitely {a : Nat → Nat} (ha : Rule a) (N : Nat) :
    ∃ j ≥ N, Exclusive (a j) := by
  apply Classical.byContradiction
  intro hnone
  have hno (j : Nat) (hj : N ≤ j) : ¬ Exclusive (a j) := fun h => hnone ⟨j, hj, h⟩
  have h2 : Accompanies a 2 := ⟨N, fun j hj hd =>
    ⟨hd, Classical.byContradiction (fun h => hno j hj (Or.inl ⟨hd, h⟩))⟩⟩
  have hall (p : Nat) (hp : Prime p) : OmitsPower a p := by
    by_cases hs : ∃ j, 0 < j ∧ p ∣ a j
    · obtain ⟨j, hj, hd⟩ := hs
      have hh := propagate ha (Accompanies a) h2
        (fun p q hp hq hl => accompanies_across ha hp hq hl) j p hj hp hd
      exact omits_of_accompanies hp hh
    · refine ⟨1, by decide, fun j hj he => hs ⟨j, hj, ?_⟩⟩
      simpa only [he, Nat.pow_one] using Nat.dvd_refl p
  obtain ⟨B, hB⟩ := prefix_bound a N
  obtain ⟨C, hC⟩ := bounded_unused_powers hall (max B 3)
  obtain ⟨M, hM⟩ := eventually_gt ha.injective C
  obtain ⟨j, hj, hj2⟩ := two_recurs ha (max (max N M) 4)
  have hj3 : 3 ∣ a j := Classical.byContradiction (fun h =>
    hno j (by omega) (Or.inl ⟨hj2, h⟩))
  let n := j - 1
  have hn : 3 ≤ n ∧ n + 1 = j := by dsimp [n]; omega
  have hs := ha.choose n hn.1
  rw [hn.2] at hs
  have hn2 := not_dvd_of_coprime (by decide : 1 < 2) hs.1.2.1.symm hj2
  obtain ⟨w, hw, hwn, hww, hg⟩ := hs.1.2.2.1
  obtain ⟨p, hp, hpw, hpj⟩ := shared_prime hg
  have hpn := not_dvd_of_coprime hp.1 hs.1.2.1.symm hpj
  by_cases hpB : p ≤ max B 3
  · obtain ⟨e, he, hle, hmiss⟩ := hC p hp hpB
    let v := p ^ e
    have hv : 0 < v := Nat.pow_pos (Nat.zero_lt_of_lt hp.1)
    have hc : (a n).Coprime v := (coprime_prime hp hpn).symm.pow_right _
    have he' : Eligible a n v := ⟨hv, hc,
      ⟨w, hw, hwn, hww, gcd_gt_of_dvd hp.1 hv hpw (dvd_power he)⟩, fun i hi _ => hmiss i hi⟩
    have hs' := hs.2 _ he'
    have := hM j (by omega)
    dsimp [v] at hs'
    omega
  · have hp3 : 3 < p := by omega
    have hpgt := hp.1
    have hv : 0 < 2 * p := by omega
    have hcop : (a n).Coprime (2 * p) :=
      (coprime_prime prime_two hn2).symm.mul_right (coprime_prime hp hpn).symm
    have h3v : ¬ 3 ∣ 2 * p := by
      intro h
      have h32 := prime_coprime prime_three prime_two (by decide)
      have := prime_dvd_prime prime_three hp (h32.dvd_of_dvd_mul_left h)
      omega
    have hex : Exclusive (2 * p) := Or.inl ⟨Nat.dvd_mul_right _ _, h3v⟩
    have he' : Eligible a n (2 * p) := ⟨hv, hcop,
      ⟨w, hw, hwn, hww, gcd_gt_of_dvd hp.1 hv hpw (Nat.dvd_mul_left _ _)⟩,
      fun i _ _ he => by
        by_cases hi : N ≤ i
        · exact hno i hi (he ▸ hex)
        · have := hB i (by omega)
          omega⟩
    have hmin := hs.2 _ he'
    have h2p := prime_coprime prime_two hp (by omega)
    have hd : 2 * p ∣ a j := h2p.mul_dvd_of_dvd_of_dvd hj2 hpj
    have hge := Nat.le_of_dvd (ha.positive (show 0 < j by omega)) hd
    exact h3v ((Nat.le_antisymm hmin hge) ▸ hj3)


private def HasPowers (a : Nat → Nat) (p : Nat) : Prop :=
  ∀ e, 0 < e → ∃ i, 0 < i ∧ a i = p ^ e

private theorem late_power {a : Nat → Nat} {p : Nat}
    (hp : Prime p) (h : HasPowers a p) (N : Nat) : ∃ j ≥ N, ∃ e, 0 < e ∧ a j = p ^ e := by
  obtain ⟨B, hB⟩ := prefix_bound a N
  obtain ⟨j, _, he⟩ := h (B + 1) (by omega)
  have hlarge := power_gt hp (B + 1)
  have hj : N ≤ j := Nat.le_of_not_gt (fun hl => by have := hB j hl; omega)
  exact ⟨j, hj, B + 1, by omega, he⟩

private theorem powers_from_exclusive {a : Nat → Nat} (ha : Rule a) {p q : Nat}
    (hp : Prime p) (hq : Prime q) (hl : Linked a p q)
    (h : ∀ N, ∃ n ≥ N, q ∣ a n ∧ ¬ p ∣ a n) : HasPowers a p := by
  intro e he
  by_cases hseen : ∃ j, 0 < j ∧ a j = p ^ e
  · exact hseen
  · let v := p ^ e
    have hv : 0 < v := Nat.pow_pos (Nat.zero_lt_of_lt hp.1)
    obtain ⟨_, i, hi, hpi, hqi⟩ := hl
    obtain ⟨M, hM⟩ := eventually_gt ha.injective v
    obtain ⟨n, hn, hqn, hnf⟩ := h (max M (i + 3))
    have hc : (a n).Coprime v := (coprime_prime hp hnf).symm.pow_right _
    have hel := linked_eligible hp hq hi (show i < n by omega) hqi hpi hqn
      (ha.positive (by omega)) (dvd_power he) hv hc
      (fun j hj _ hje => hseen ⟨j, hj, hje⟩)
    have hmin := (ha.choose n (by omega)).2 v hel
    have hgt := hM (n + 1) (by omega)
    omega

private theorem powers_across {a : Nat → Nat} (ha : Rule a) {p q : Nat}
    (hp : Prime p) (hq : Prime q) (hl : Linked a p q) (h : HasPowers a p) :
    HasPowers a q := by
  apply powers_from_exclusive ha hq hp hl.symm
  intro N
  obtain ⟨n, hn, e, he, hne⟩ := late_power hp h N
  exact ⟨n, hn, hne ▸ dvd_power he,
    fun hd => hl.1 (prime_dvd_power hq hp (hne ▸ hd)).symm⟩

private theorem powers_two {a : Nat → Nat} (ha : Rule a) : HasPowers a 2 := by
  by_cases h : ∀ N, ∃ j ≥ N, 2 ∣ a j ∧ ¬ 3 ∣ a j
  · have h3 : HasPowers a 3 := powers_from_exclusive ha prime_three prime_two (seed_edge ha).symm h
    exact powers_across ha prime_three prime_two (seed_edge ha).symm h3
  · have hh : ∃ N, ¬ ∃ j ≥ N, 2 ∣ a j ∧ ¬ 3 ∣ a j := by
      apply Classical.byContradiction
      intro hh
      exact h (fun N => Classical.byContradiction (fun hN => hh ⟨N, hN⟩))
    obtain ⟨M, hM⟩ := hh
    apply powers_from_exclusive ha prime_two prime_three (seed_edge ha)
    intro N
    obtain ⟨j, hj, hl | hr⟩ := exclusive_infinitely ha (max N M)
    · exact False.elim (hM ⟨j, by omega, hl⟩)
    · exact ⟨j, by omega, hr⟩

theorem every_prime_seen {a : Nat → Nat} (ha : Rule a) {p : Nat} (hp : Prime p) :
    ∃ i, 0 < i ∧ p ∣ a i := by
  apply Classical.byContradiction
  intro h
  have h2 : ¬ p ∣ 2 := fun hd => h ⟨3, by decide, ha.third ▸ hd⟩
  let v := 3 * p
  have hv : 0 < v := by have := hp.1; dsimp [v]; omega
  obtain ⟨N, hN⟩ := eventually_gt ha.injective v
  obtain ⟨n, hn, e, he, hne⟩ := late_power prime_two (powers_two ha) (max 3 N)
  have h2v : (2 : Nat).Coprime v := (prime_coprime prime_two prime_three (by decide)).mul_right
    (coprime_prime hp h2).symm
  have hc : (a n).Coprime v := hne ▸ h2v.pow_left _
  have h2i : 2 ∣ a 2 := by rw [ha.second]; decide
  have h3i : 3 ∣ a 2 := by rw [ha.second]; decide
  have he' := linked_eligible prime_three prime_two (i := 2) (n := n) (v := v)
    (by decide) (by omega) h2i h3i (hne ▸ dvd_power he) (ha.positive (by omega))
    (Nat.dvd_mul_right 3 p) hv hc (fun i hi _ he => h ⟨i, hi, he ▸ Nat.dvd_mul_left p 3⟩)
  have hle := (ha.choose n (by omega)).2 _ he'
  have := hN (n + 1) (by omega)
  omega

theorem every_prime_power {a : Nat → Nat} (ha : Rule a) {p e : Nat} (hp : Prime p) (he : 0 < e) :
    ∃ i, 0 < i ∧ a i = p ^ e := by
  obtain ⟨i, hi, hd⟩ := every_prime_seen ha hp
  exact propagate ha (HasPowers a) (powers_two ha)
    (fun p q hp hq hl => powers_across ha hp hq hl) i p hi hp hd e he

theorem surjective_positive {a : Nat → Nat} (ha : Rule a) {v : Nat} (hv : 0 < v) :
    ∃ i, 0 < i ∧ a i = v := by
  apply Classical.byContradiction
  intro h
  have hv1 : 1 < v := by
    have hne : v ≠ 1 := fun he => h ⟨1, by decide, ha.first.trans he.symm⟩
    omega
  obtain ⟨N, hN⟩ := eventually_gt ha.injective v
  have transfer (p q : Nat) (hp : Prime p) (hq : Prime q) (hl : Linked a p q)
      (hpv : p ∣ v) : q ∣ v := by
    apply Classical.byContradiction
    intro hqv
    obtain ⟨_, i, hi, hpi, hqi⟩ := hl
    obtain ⟨n, hn, e, he, hne⟩ :=
      late_power hq (fun _ => every_prime_power ha hq) (max N (i + 3))
    have hc : (a n).Coprime v := hne ▸ (coprime_prime hq hqv).pow_left _
    have hel := linked_eligible hp hq hi (show i < n by omega) hqi hpi
      (hne ▸ dvd_power he) (ha.positive (by omega)) hpv hv hc (fun j hj _ he => h ⟨j, hj, he⟩)
    have hle := (ha.choose n (by omega)).2 _ hel
    have := hN (n + 1) (by omega)
    omega
  by_cases h2v : 2 ∣ v
  · obtain ⟨q, hq, hd⟩ := prime_factor (show 1 < v + 1 by omega)
    obtain ⟨j, hj, hja⟩ := every_prime_seen ha hq
    have hqv := propagate ha (fun p => p ∣ v) h2v transfer j q hj hq hja
    have ho : q ∣ 1 := (Nat.dvd_add_iff_right hqv).mpr hd
    have := Nat.dvd_one.mp ho
    have := hq.1
    omega
  · obtain ⟨q, hq, hd⟩ := prime_factor hv1
    obtain ⟨j, hj, hja⟩ := every_prime_seen ha hq
    have hqv := propagate ha (fun p => ¬ p ∣ v) h2v
      (fun p q hp hq hl hpv hqv => hpv (transfer q p hq hp hl.symm hqv)) j q hj hq hja
    exact hqv hd

end A374645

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

end A374645

namespace A374645

open OMA.S_oeis_a374645 (Ok tab)
open A373390 (EligibleWith)

private def initialTerms (n : Nat) : List Nat :=
  (List.range n).map (fun i => a (i + 1))

private theorem mem_prefix (n v : Nat) :
    v ∈ initialTerms n ↔ ∃ j, 0 < j ∧ j ≤ n ∧ a j = v := by
  simp only [initialTerms, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i + 1, by omega, by omega, he⟩
  · rintro ⟨j, hj, hjn, he⟩
    exact ⟨j - 1, by omega, by rwa [show j - 1 + 1 = j by omega]⟩

private theorem prefix_succ (n : Nat) : initialTerms (n + 1) = initialTerms n ++ [a (n + 1)] := by
  simp [initialTerms, List.range_succ]

private theorem prefix_last (n : Nat) : (initialTerms (n + 1)).getLastD 0 = a (n + 1) := by
  rw [prefix_succ]
  simp [List.getLastD_eq_getLast?, List.getLast?_append]

private theorem eligible_prefix (n v : Nat) (hn : 0 < n) :
    Eligible a n v ↔ 1 ≤ v ∧ v ∉ initialTerms n ∧ Ok (initialTerms n) v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hdrop : (initialTerms (k + 1)).dropLast = initialTerms k := by rw [prefix_succ, List.dropLast_concat]
  simp only [EligibleWith, Eligible, linkedWitness, decide_eq_true_eq, Ok,
    prefix_last, hdrop, mem_prefix]
  constructor
  · rintro ⟨hv, hc, ⟨j, hj, hjn, hl, hg⟩, hf⟩
    refine ⟨hv, ?_, hc, a j, ⟨j, hj, by omega, rfl⟩, ?_, ?_⟩
    · rintro ⟨i, hi, hik, he⟩
      exact hf i hi hik he
    · rwa [Nat.gcd_comm]
    · rwa [Nat.gcd_comm]
  · rintro ⟨hv, hf, hc, w, ⟨j, hj, hjk, he⟩, hl, hg⟩
    subst w
    refine ⟨hv, hc, ⟨j, hj, by omega, ?_, ?_⟩, fun i hi hik he' => hf ⟨i, hi, hik, he'⟩⟩
    · rwa [Nat.gcd_comm]
    · rwa [Nat.gcd_comm]

private theorem upstream_tab (k : Nat) : tab k = initialTerms (k + 3) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tab, ih]
    obtain ⟨ha, hmin⟩ := follows_rule.choose (k + 3) (by omega)
    let S : Set Nat := {v | 1 ≤ v ∧ v ∉ initialTerms (k + 3) ∧ Ok (initialTerms (k + 3)) v}
    have hm : a (k + 3 + 1) ∈ S := (eligible_prefix _ _ (by omega)).mp ha
    have hS : S.Nonempty := ⟨_, hm⟩
    have hs : sInf S = a (k + 3 + 1) :=
      Nat.le_antisymm (Nat.sInf_le hm)
        (hmin _ ((eligible_prefix _ _ (by omega)).mpr (Nat.sInf_mem hS)))
    change initialTerms (k + 3) ++ [sInf S] = initialTerms (k + 3 + 1)
    rw [hs]
    exact (prefix_succ (k + 3)).symm

private theorem upstream_a (n : Nat) (hn : 1 ≤ n) : OMA.S_oeis_a374645.a n = a n := by
  unfold OMA.S_oeis_a374645.a
  rw [upstream_tab]
  have hi : n - 1 < (initialTerms (n - 1 + 3)).length := by simp [initialTerms]
  have he : (initialTerms (n - 1 + 3))[n - 1] = a n := by
    simp [initialTerms, show n - 1 + 1 = n by omega]
  simp [List.getD, List.getElem?_eq_getElem hi, he]

end A374645

theorem OMA.solution : OMA.R_oeis_a374645_R1.H2 := by
  intro m hm
  obtain ⟨n, hn, he⟩ := A374645.surjective_positive A374645.follows_rule hm
  exact ⟨n, hn, (A374645.upstream_a n hn).trans he⟩
