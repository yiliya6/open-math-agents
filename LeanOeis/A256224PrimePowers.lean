import Std

namespace A256224PrimePowers

/-- Primality with its elementary divisor characterization. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def PrimePower (n : Nat) : Prop := ∃ p e : Nat, Prime p ∧ 0 < e ∧ n = p ^ e

/-- The indexed greedy constraints of A256224, using zero-based indices.
The lower bound on the two-back index excludes the initial seed triple. -/
structure Rule (a : Nat → Nat) : Prop where
  injective : Function.Injective a
  adjacent : ∀ n, (a n).Coprime (a (n + 1))
  linked : ∀ n, 1 ≤ n → PrimePower ((a n).gcd (a (n + 2)))
  least : ∀ n v, 1 ≤ n → 0 < v → (∀ i < n + 2, a i ≠ v) →
    PrimePower ((a n).gcd v) → (a (n + 1)).Coprime v → a (n + 2) ≤ v

def Recurs (a : Nat → Nat) (p : Nat) : Prop := ∀ N, ∃ n ≥ N, p ∣ a n

private theorem prime_two : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have h := Nat.le_of_dvd (by decide : 0 < 2) hd
  have h0 : d ≠ 0 := by
    intro hz
    simp [hz] at hd
  omega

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

private theorem power_divisor {p d : Nat} (hp : Prime p) (e : Nat) (hd : d ∣ p ^ e) :
    ∃ j, d = p ^ j := by
  induction e generalizing d with
  | zero =>
    exact ⟨0, Nat.dvd_one.mp (by simpa using hd)⟩
  | succ e ih =>
    rw [Nat.pow_succ] at hd
    by_cases hpd : p ∣ d
    · obtain ⟨q, hq⟩ := hpd
      rw [hq, Nat.mul_comm (p ^ e) p] at hd
      have h := (Nat.mul_dvd_mul_iff_left (show 0 < p from Nat.zero_lt_of_lt hp.1)).mp hd
      obtain ⟨j, rfl⟩ := ih h
      exact ⟨j + 1, by rwa [Nat.pow_succ, Nat.mul_comm]⟩
    · have hcop : d.Coprime p := (coprime_prime hp hpd).symm
      exact ih (hcop.dvd_of_dvd_mul_right hd)

theorem power_gcd {p x e : Nat} (hp : Prime p) (he : 0 < e) (hx : p ∣ x) :
    PrimePower (x.gcd (p ^ e)) := by
  let g := x.gcd (p ^ e)
  have hpw : p ∣ p ^ e := by simpa using Nat.pow_dvd_pow p (show 1 ≤ e from he)
  have hpg : p ∣ g := Nat.dvd_gcd hx hpw
  obtain ⟨j, hj⟩ := power_divisor hp e (Nat.gcd_dvd_right x (p ^ e))
  have hjpos : 0 < j := by
    cases j with
    | zero =>
      change p ∣ x.gcd (p ^ e) at hpg
      rw [hj, Nat.pow_zero] at hpg
      have h := Nat.dvd_one.mp hpg
      have hgt := hp.1
      omega
    | succ j => omega
  exact ⟨p, j, hp, hjpos, hj⟩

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

private theorem eventual_no {a : Nat → Nat} {p : Nat} (h : ¬ Recurs a p) :
    ∃ N, ∀ n ≥ N, ¬ p ∣ a n := by
  by_cases he : ∃ N, ∀ n ≥ N, ¬ p ∣ a n
  · exact he
  · refine False.elim (h (fun N => Classical.byContradiction (fun hN => he ⟨N, ?_⟩)))
    exact fun n hn hd => hN ⟨n, hn, hd⟩

private theorem bounded_prefix (a : Nat → Nat) (M : Nat) :
    ∃ B, ∀ n < M, a n ≤ B := by
  induction M with
  | zero => exact ⟨0, fun n hn => by omega⟩
  | succ M ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (a M), fun n hn => ?_⟩
    by_cases he : n = M
    · subst n
      omega
    · have := hB n (by omega)
      omega

private theorem globally_bounded {a : Nat → Nat} {p : Nat} (h : ¬ Recurs a p) :
    ∃ B, ∀ n, p ∣ a n → a n ≤ B := by
  obtain ⟨N, hN⟩ := eventual_no h
  obtain ⟨B, hB⟩ := bounded_prefix a N
  refine ⟨B, fun n hd => hB n ?_⟩
  by_cases h : n < N
  · exact h
  · exact False.elim (hN n (by omega) hd)

private theorem eventual_large_factors {a : Nat → Nat}
    (h : ∀ p, Prime p → ¬ Recurs a p) (B : Nat) :
    ∃ N, ∀ n ≥ N, ∀ p, Prime p → p ≤ B → ¬ p ∣ a n := by
  induction B with
  | zero =>
    exact ⟨0, fun n _ p hp hb => False.elim (by have := hp.1; omega)⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hprime : Prime (B + 1)
    · obtain ⟨M, hM⟩ := eventual_no (h _ hprime)
      refine ⟨max N M, fun n hn p hp hle => ?_⟩
      by_cases he : p = B + 1
      · subst p
        exact hM n (by omega)
      · exact hN n (by omega) p hp (by omega)
    · exact ⟨N, fun n hn p hp hle =>
        hN n hn p hp (by have hne : p ≠ B + 1 := fun e => hprime (e ▸ hp); omega)⟩

/-- Some prime must divide arbitrarily late terms of any sequence obeying the
prime-power greedy rule. Otherwise late terms strictly decrease every two steps. -/
theorem some_prime_recurs {a : Nat → Nat} (ha : Rule a) : ∃ p, Prime p ∧ Recurs a p := by
  by_cases he : ∃ p, Prime p ∧ Recurs a p
  · exact he
  · exfalso
    have hall (p : Nat) (hp : Prime p) : ¬ Recurs a p := fun hr => he ⟨p, hp, hr⟩
    obtain ⟨B, hB⟩ := globally_bounded (hall 2 prime_two)
    obtain ⟨N, hN⟩ := eventual_large_factors hall (max B 2)
    obtain ⟨M, hM⟩ := eventually_gt ha.injective (max B 2)
    let K := max (max N M) 1
    have descent (n : Nat) (hn : K ≤ n) : a (n + 2) < a n := by
      have hn' : 1 ≤ n := by dsimp [K] at hn; omega
      have Nn : N ≤ n := by dsimp [K] at hn; omega
      have Mn : M ≤ n := by dsimp [K] at hn; omega
      have hodd (i : Nat) (hi : n ≤ i) : ¬ 2 ∣ a i :=
        hN i (by omega) 2 prime_two (by omega)
      have hnx : 1 < a n := by have := hM n Mn; omega
      obtain ⟨p, hp, hpx⟩ := prime_factor hnx
      have hlarge : B < p := by
        by_cases hb : B < p
        · exact hb
        · exact False.elim (hN n Nn p hp (by omega) hpx)
      have hpos := hp.1
      have hy2 := coprime_prime prime_two (hodd (n + 1) (by omega))
      have hyp := Nat.Coprime.coprime_dvd_left hpx (ha.adjacent n)
      have hy : (a (n + 1)).Coprime (p * 2) := hyp.symm.mul_right hy2.symm
      have hx2 := coprime_prime prime_two (hodd n (by omega))
      have hlink : PrimePower ((a n).gcd (p * 2)) := by
        rw [Nat.gcd_comm, hx2.gcd_mul_right_cancel, Nat.gcd_eq_left hpx]
        exact ⟨p, 1, hp, by decide, by simp⟩
      have hnu (i : Nat) (_ : i < n + 2) : a i ≠ p * 2 := by
        intro hi
        have hd : 2 ∣ a i := by rw [hi]; exact Nat.dvd_mul_left 2 p
        have hb := hB i hd
        omega
      have hle := ha.least n (p * 2) hn' (by omega) hnu hlink hy
      obtain ⟨q, hq⟩ := hpx
      by_cases hq3 : 3 ≤ q
      · have hm := Nat.mul_le_mul_left p hq3
        omega
      · have hq1 : q = 1 := by
          have hnpos := hM n Mn
          have hne : q ≠ 2 := by
            intro he
            apply hodd n (by omega)
            rw [hq, he]
            exact Nat.dvd_mul_left 2 p
          have hne0 : q ≠ 0 := by intro he; simp [he] at hq; omega
          omega
        have heq : a n = p := by simpa [hq1] using hq
        have hl := ha.linked n hn'
        rw [heq] at hl
        obtain ⟨r, e, hr, he, hg⟩ := hl
        have hgpos : 1 < p.gcd (a (n + 2)) := by
          rw [hg]
          exact Nat.lt_of_lt_of_le hr.1 (Nat.le_pow he)
        have hpg : p.gcd (a (n + 2)) = p := by
          rcases hp.2 _ (Nat.gcd_dvd_left _ _) with h | h
          · rw [h] at hgpos
            omega
          · exact h
        have hpd : p ∣ a (n + 2) := hpg ▸ Nat.gcd_dvd_right p (a (n + 2))
        obtain ⟨d, hd⟩ := hpd
        have hne : d ≠ 2 := by
          intro he
          apply hodd (n + 2) (by omega)
          rw [hd, he]
          exact Nat.dvd_mul_left 2 p
        have hne1 : d ≠ 1 := by
          intro he
          have he' : a (n + 2) = a n := by rw [hd, he, Nat.mul_one, heq]
          have := ha.injective he'
          omega
        have hne0 : d ≠ 0 := by intro he; simp [he] at hd; have := hM (n + 2) (by omega); omega
        have hd3 : 3 ≤ d := by omega
        have hm := Nat.mul_le_mul_left p hd3
        omega
    have hchain : ∀ k, a (K + 2 * k) + k ≤ a K := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hd := descent (K + 2 * k) (by omega)
        have he : K + 2 * (k + 1) = K + 2 * k + 2 := by omega
        rw [he]
        omega
    have := hchain (a K + 1)
    omega

/-- Every prime divides arbitrarily late terms of a sequence obeying the rule. -/
theorem every_prime_recurs {a : Nat → Nat} (ha : Rule a) {q : Nat} (hq : Prime q) :
    Recurs a q := by
  by_cases h : Recurs a q
  · exact h
  · exfalso
    obtain ⟨p, hp, hrec⟩ := some_prime_recurs ha
    obtain ⟨N, hN⟩ := eventual_no h
    obtain ⟨B, hB⟩ := globally_bounded h
    let v := p ^ (B + 1) * q
    have hv : B < v := by
      have he := power_gt hp (B + 1)
      have hqpos := hq.1
      have hle := Nat.mul_le_mul_left (p ^ (B + 1)) (show 1 ≤ q by omega)
      rw [Nat.mul_one] at hle
      dsimp [v]
      omega
    obtain ⟨M, hM⟩ := eventually_gt ha.injective v
    obtain ⟨n, hn, hpn⟩ := hrec (max (max N M) 1)
    have hxq := coprime_prime hq (hN n (by omega))
    have hyq := coprime_prime hq (hN (n + 1) (by omega))
    have hyp := (Nat.Coprime.coprime_dvd_left hpn (ha.adjacent n)).symm
    have hlink : PrimePower ((a n).gcd v) := by
      unfold v
      rw [Nat.gcd_comm, hxq.gcd_mul_right_cancel, Nat.gcd_comm]
      exact power_gcd hp (by omega) hpn
    have hnu (i : Nat) (hi : i < n + 2) : a i ≠ v := by
      intro he
      have hqi : q ∣ a i := by rw [he]; exact Nat.dvd_mul_left _ _
      have := hB i hqi
      omega
    have hle := ha.least n v (by omega) (by omega) hnu hlink
      ((hyp.pow_right _).mul_right hyq.symm)
    have := hM (n + 2) (by omega)
    omega

/-- All prime powers appear in the greedy sequence. -/
theorem every_prime_power_occurs {a : Nat → Nat} (ha : Rule a) {p e : Nat}
    (hp : Prime p) (he : 0 < e) : ∃ n, a n = p ^ e := by
  by_cases hex : ∃ n, a n = p ^ e
  · exact hex
  · exfalso
    obtain ⟨M, hM⟩ := eventually_gt ha.injective (p ^ e)
    obtain ⟨n, hn, hpn⟩ := every_prime_recurs ha hp (max M 1)
    have hyp := (Nat.Coprime.coprime_dvd_left hpn (ha.adjacent n)).symm
    have hle := ha.least n (p ^ e) (by omega) (by have := power_gt hp e; omega)
      (fun i _ hi => hex ⟨i, hi⟩) (power_gcd hp he hpn) (hyp.pow_right e)
    have := hM (n + 2) (by omega)
    omega

private theorem arbitrarily_late_power {a : Nat → Nat} (ha : Rule a) {p : Nat}
    (hp : Prime p) (N : Nat) : ∃ i ≥ N, ∃ e, 0 < e ∧ a i = p ^ e := by
  obtain ⟨B, hB⟩ := bounded_prefix a N
  obtain ⟨i, hi⟩ := every_prime_power_occurs ha hp (e := B + 1) (by omega)
  have hpow := power_gt hp (B + 1)
  refine ⟨i, ?_, B + 1, by omega, hi⟩
  by_cases h : i < N
  · have := hB i h
    omega
  · omega

private theorem distinct_primes_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : p.Coprime q := by
  apply coprime_prime hp
  intro h
  rcases hq.2 p h with ho | he
  · have := hp.1
    omega
  · exact hne he

private theorem prime_not_dvd_power {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) (e : Nat) : ¬ p ∣ q ^ e := by
  intro hd
  have hc := (distinct_primes_coprime hp hq hne).pow_right e
  have he := Nat.gcd_eq_left hd
  have ho := hc.gcd_eq_one
  have hpos := hp.1
  omega

private theorem share_step {a : Nat → Nat} (ha : Rule a) {p q e f n : Nat}
    (hp : Prime p) (hq : Prime q) (he : 0 < e) (hn : 1 ≤ n)
    (hpn : p ∣ a n) (hqn : ¬ q ∣ a n)
    (hmissing : ∀ i, a i ≠ p ^ e * q ^ f)
    (hlarge : p ^ e * q ^ f < a (n + 2)) : q ∣ a (n + 1) := by
  by_cases hqd : q ∣ a (n + 1)
  · exact hqd
  · exfalso
    have hcop := ((coprime_prime hq hqn).pow_left f)
    have hlink : PrimePower ((a n).gcd (p ^ e * q ^ f)) := by
      rw [Nat.gcd_comm, hcop.gcd_mul_right_cancel, Nat.gcd_comm]
      exact power_gcd hp he hpn
    have hpy := (Nat.Coprime.coprime_dvd_left hpn (ha.adjacent n)).symm
    have hqy := (coprime_prime hq hqd).symm
    have hpos : 0 < p ^ e * q ^ f :=
      Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) (Nat.pow_pos (by have := hq.1; omega))
    have hle := ha.least n _ hn hpos (fun i _ => hmissing i) hlink
      ((hpy.pow_right e).mul_right (hqy.pow_right f))
    omega

private theorem no_adjacent_share {a : Nat → Nat} (ha : Rule a) {p n : Nat}
    (hp : Prime p) (hd : p ∣ a n) : ¬ p ∣ a (n + 1) := by
  intro hd'
  have hg := Nat.dvd_gcd hd hd'
  rw [(ha.adjacent n).gcd_eq_one] at hg
  have ho := Nat.dvd_one.mp hg
  have := hp.1
  omega

/-- Every product of powers of two distinct primes appears. A missing target
would force an alternating tail of multiples of its two primes. -/
theorem every_two_prime_product_occurs {a : Nat → Nat} (ha : Rule a) {p q e f : Nat}
    (hp : Prime p) (hq : Prime q) (hne : p ≠ q) (he : 0 < e) (hf : 0 < f) :
    ∃ n, a n = p ^ e * q ^ f := by
  by_cases hex : ∃ n, a n = p ^ e * q ^ f
  · exact hex
  · exfalso
    obtain ⟨M, hM⟩ := eventually_gt ha.injective (p ^ e * q ^ f)
    obtain ⟨N, hN, j, hjpos, hj⟩ := arbitrarily_late_power ha hp (max M 1)
    have hmiss : ∀ i, a i ≠ p ^ e * q ^ f := fun i hi => hex ⟨i, hi⟩
    have alternating (k : Nat) : (p ∣ a (N + k) ∧ ¬ q ∣ a (N + k)) ∨
        (q ∣ a (N + k) ∧ ¬ p ∣ a (N + k)) := by
      induction k with
      | zero =>
        simp only [Nat.add_zero, hj]
        exact Or.inl ⟨by simpa using Nat.pow_dvd_pow p (show 1 ≤ j from hjpos),
          prime_not_dvd_power hq hp hne.symm j⟩
      | succ k ih =>
        have hge : 1 ≤ N + k := by omega
        have hlarge := hM (N + k + 2) (by omega)
        rcases ih with ⟨hp', hq'⟩ | ⟨hq', hp'⟩
        · exact Or.inr ⟨share_step ha hp hq he hge hp' hq' hmiss hlarge,
            no_adjacent_share ha hp hp'⟩
        · have hg : q ^ f * p ^ e = p ^ e * q ^ f := Nat.mul_comm _ _
          exact Or.inl ⟨share_step ha (f := e) (n := N + k) hq hp hf hge hq' hp'
              (by simpa only [hg] using hmiss) (by simpa only [hg] using hlarge),
            no_adjacent_share ha hq hq'⟩
    have hprod : 1 < p * q + 1 := Nat.lt_succ_of_le (Nat.mul_pos
      (by have := hp.1; omega) (by have := hq.1; omega))
    obtain ⟨r, hr, hrd⟩ := prime_factor hprod
    have hnep : p ≠ r := by
      intro he
      subst r
      have hd := Nat.dvd_sub hrd (Nat.dvd_mul_right p q)
      rw [show p * q + 1 - p * q = 1 by omega] at hd
      have := Nat.dvd_one.mp hd
      have := hp.1
      omega
    have hneq : q ≠ r := by
      intro he
      subst r
      have hd := Nat.dvd_sub hrd (Nat.dvd_mul_left q p)
      rw [show p * q + 1 - p * q = 1 by omega] at hd
      have := Nat.dvd_one.mp hd
      have := hq.1
      omega
    obtain ⟨i, hi, l, _, hl⟩ := arbitrarily_late_power ha hr N
    have h := alternating (i - N)
    rw [Nat.add_sub_of_le hi, hl] at h
    rcases h with ⟨hd, _⟩ | ⟨hd, _⟩
    · exact prime_not_dvd_power hp hr hnep l hd
    · exact prime_not_dvd_power hq hr hneq l hd

/-- A missing value forces arbitrarily late transitions from a gcd having
more than one prime factor to a term coprime to that value. -/
theorem missing_forces_mixed_exit {a : Nat → Nat} (ha : Rule a) {m : Nat}
    (hm : 1 < m) (hmissing : ∀ i, a i ≠ m) (B : Nat) :
    ∃ n ≥ B, ¬ (a n).Coprime m ∧ (a (n + 1)).Coprime m ∧
      ¬ PrimePower ((a n).gcd m) := by
  obtain ⟨p, hp, hpm⟩ := prime_factor hm
  obtain ⟨q, hq, hqm⟩ := prime_factor (show 1 < m + 1 by omega)
  have hqnm : ¬ q ∣ m := by
    intro hd
    have he := Nat.dvd_sub hqm hd
    rw [show m + 1 - m = 1 by omega] at he
    have h₁ := Nat.dvd_one.mp he
    have h₂ := hq.1
    omega
  obtain ⟨M, hM⟩ := eventually_gt ha.injective m
  obtain ⟨i, hi, e, hep, hei⟩ := arbitrarily_late_power ha hp (max (max B M) 1)
  have hpi : p ∣ a i := by
    rw [hei]
    simpa using Nat.pow_dvd_pow p (show 1 ≤ e from hep)
  have hnon : ¬ (a i).Coprime m := by
    intro hc
    have hd := Nat.dvd_gcd hpi hpm
    rw [hc.gcd_eq_one] at hd
    have he := Nat.dvd_one.mp hd
    have hp' := hp.1
    omega
  have hexit : ∃ n ≥ i, ¬ (a n).Coprime m ∧ (a (n + 1)).Coprime m := by
    by_cases he : ∃ n ≥ i, ¬ (a n).Coprime m ∧ (a (n + 1)).Coprime m
    · exact he
    · exfalso
      have hh (k : Nat) : ¬ (a (i + k)).Coprime m := by
        induction k with
        | zero => exact hnon
        | succ k ih =>
          intro hc
          exact he ⟨i + k, by omega, ih, hc⟩
      obtain ⟨j, hj, f, _, hjq⟩ := arbitrarily_late_power ha hq i
      have hc : (a j).Coprime m := by
        rw [hjq]
        exact (coprime_prime hq hqnm).pow_left f
      have hbad := hh (j - i)
      rw [Nat.add_sub_of_le hj] at hbad
      exact hbad hc
  obtain ⟨n, hn, hnc, hnext⟩ := hexit
  refine ⟨n, by omega, hnc, hnext, ?_⟩
  intro hpw
  have hle := ha.least n m (by omega) (by omega) (fun j _ => hmissing j) hpw hnext
  have := hM (n + 2) (by omega)
  omega

end A256224PrimePowers

#print axioms A256224PrimePowers.some_prime_recurs

#print axioms A256224PrimePowers.every_prime_recurs
#print axioms A256224PrimePowers.every_prime_power_occurs

#print axioms A256224PrimePowers.every_two_prime_product_occurs

#print axioms A256224PrimePowers.missing_forces_mixed_exit
