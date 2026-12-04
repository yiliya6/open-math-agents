import LeanOeis.A256224PrimePowers

namespace A373860Surjectivity

open A256224PrimePowers (Prime prime_factor eventually_gt)

/-- `j` is the last index before `n` of the same parity of value as `n`. -/
structure Reference (a : Nat → Nat) (n j : Nat) : Prop where
  before : j < n
  parity : a j % 2 = a n % 2
  latest : ∀ k, j < k → k < n → a k % 2 ≠ a n % 2

theorem Reference.unique {a : Nat → Nat} {n i j : Nat}
    (hi : Reference a n i) (hj : Reference a n j) : i = j := by
  by_cases h : i = j
  · exact h
  · have hl : i < j ∨ j < i := by omega
    rcases hl with hl | hl
    · exact False.elim (hi.latest j hl hj.before hj.parity)
    · exact False.elim (hj.latest i hl hi.before hi.parity)

/-- The A373860 rule, starting at zero with the four values 1, 2, 3, 4. -/
structure Rule (a : Nat → Nat) : Prop where
  first : a 0 = 1
  second : a 1 = 2
  third : a 2 = 3
  fourth : a 3 = 4
  positive : ∀ i, 0 < a i
  injective : Function.Injective a
  choose : ∀ n, 3 ≤ n → ∃ j, Reference a n j ∧ 1 < (a j).gcd (a (n + 1)) ∧
    ∀ v, 0 < v → 1 < (a j).gcd v → (∀ k ≤ n, a k ≠ v) → a (n + 1) ≤ v

theorem gcd_gt_of_dvd {r v p : Nat} (hp : 1 < p) (hv : 0 < v) (hr : p ∣ r) (hd : p ∣ v) :
    1 < r.gcd v :=
  Nat.lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right r hv) (Nat.dvd_gcd hr hd))

/-- The seeds and the greedy rule determine every term. -/
theorem unique {a b : Nat → Nat} (ha : Rule a) (hb : Rule b) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hseed : n < 4
    · have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl
      · exact ha.first.trans hb.first.symm
      · exact ha.second.trans hb.second.symm
      · exact ha.third.trans hb.third.symm
      · exact ha.fourth.trans hb.fourth.symm
    · let m := n - 1
      have hm : 3 ≤ m := by dsimp [m]; omega
      have he : m + 1 = n := by dsimp [m]; omega
      obtain ⟨i, hi, haig, hamin⟩ := ha.choose m hm
      obtain ⟨j, hj, hbjg, hbmin⟩ := hb.choose m hm
      have hine := hi.before
      have hleft : Reference b m i := by
        refine ⟨hine, ?_, ?_⟩
        · rw [← ih i (by omega), ← ih m (by omega)]
          exact hi.parity
        · intro k hk hk'
          rw [← ih k (by omega), ← ih m (by omega)]
          exact hi.latest k hk hk'
      have hij := hleft.unique hj
      subst j
      have hval := ih i (by omega)
      rw [he, hval] at haig hamin
      rw [he] at hbjg hbmin
      apply Nat.le_antisymm
      · apply hamin _ (hb.positive _) hbjg
        intro k hk hh
        rw [ih k (by omega)] at hh
        have := hb.injective hh
        omega
      · apply hbmin _ (ha.positive _) haig
        intro k hk hh
        rw [← ih k (by omega)] at hh
        have := ha.injective hh
        omega

private theorem prefix_bound (a : Nat → Nat) (N : Nat) : ∃ C, ∀ i < N, a i ≤ C := by
  induction N with
  | zero => exact ⟨0, by omega⟩
  | succ N ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨max C (a N), ?_⟩
    intro i hi
    by_cases he : i = N
    · subst i
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (hC i (by omega)) (Nat.le_max_left _ _)

/-- An all-odd tail would first force every sufficiently late term to be
prime, which is incompatible with the common-divisor requirement. -/
theorem even_recurs {a : Nat → Nat} (ha : Rule a) (N : Nat) : ∃ i ≥ N, 2 ∣ a i := by
  by_cases he : ∃ i ≥ N, 2 ∣ a i
  · exact he
  · obtain ⟨C, hC⟩ := prefix_bound a N
    have odd (i : Nat) (hi : N ≤ i) : a i % 2 = 1 := by
      have hno : ¬ 2 ∣ a i := fun h => he ⟨i, hi, h⟩
      rw [Nat.dvd_iff_mod_eq_zero] at hno
      omega
    have unused_even (v : Nat) (hv : C < v) (hd : 2 ∣ v) (i : Nat) : a i ≠ v := by
      intro hh
      by_cases hi : i < N
      · have := hC i hi
        omega
      · exact he ⟨i, by omega, hh.symm ▸ hd⟩
    let L := 2 * (C + 1)
    obtain ⟨T, hT⟩ := eventually_gt ha.injective (L * C)
    have tail_prime (n : Nat) (hn : 3 ≤ n) (ht : T ≤ n + 1) (hN : N ≤ n + 1) :
        Prime (a (n + 1)) := by
      obtain ⟨i, _, hg, hmin⟩ := ha.choose n hn
      obtain ⟨p, hp, hpd⟩ := prime_factor hg
      have hpr := Nat.dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hpv := Nat.dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hgt := hp.1
      by_cases hsmall : p ≤ C
      · have hpos : 0 < L * p := Nat.mul_pos (by dsimp [L]; omega) (by omega)
        have hv : C < L * p := by
          have hh := Nat.mul_le_mul_left L (show 1 ≤ p by omega)
          rw [Nat.mul_one] at hh
          dsimp [L] at hh
          dsimp [L]
          omega
        have hdiv : 2 ∣ L * p := Nat.dvd_trans (Nat.dvd_mul_right 2 (C + 1)) (Nat.dvd_mul_right L p)
        have hle := hmin (L * p) hpos (gcd_gt_of_dvd hgt hpos hpr (Nat.dvd_mul_left p L))
          (fun k _ => unused_even _ hv hdiv k)
        have hbound := Nat.mul_le_mul_left L hsmall
        have := hT (n + 1) ht
        omega
      · have hpos : 0 < 2 * p := by omega
        have hle := hmin (2 * p) hpos (gcd_gt_of_dvd hgt hpos hpr (Nat.dvd_mul_left p 2))
          (fun k _ => unused_even _ (by omega) (Nat.dvd_mul_right 2 p) k)
        obtain ⟨q, hq⟩ := hpv
        have hqpos : 0 < q := by
          have hval := ha.positive (n + 1)
          by_cases hh : q = 0
          · simp [hq, hh] at hval
          · omega
        have hqle : q ≤ 2 := (Nat.mul_le_mul_left_iff (by omega : 0 < p)).mp (by
          rw [← hq, Nat.mul_comm p 2]
          exact hle)
        have hqo := odd (n + 1) hN
        have h1 : q = 1 := by
          by_cases h2 : q = 2
          · rw [hq, h2, Nat.mul_comm, Nat.mul_mod] at hqo
            simp at hqo
          · omega
        rw [hq, h1, Nat.mul_one]
        exact hp
    let k := max (max T N) 4
    have hp : Prime (a k) := by
      have hh := tail_prime (k - 1) (by dsimp [k]; omega) (by dsimp [k]; omega)
        (by dsimp [k]; omega)
      simpa only [Nat.sub_add_cancel (by dsimp [k]; omega : 1 ≤ k)] using hh
    have hq : Prime (a (k + 2)) := tail_prime (k + 1) (by dsimp [k]; omega)
      (by dsimp [k]; omega) (by dsimp [k]; omega)
    obtain ⟨j, hj, hg, _⟩ := ha.choose (k + 1) (by dsimp [k]; omega)
    have hre : Reference a (k + 1) k := ⟨by omega,
      (odd k (by dsimp [k]; omega)).trans (odd (k + 1) (by dsimp [k]; omega)).symm,
      fun i hi hi' => by omega⟩
    have hjk := hj.unique hre
    subst j
    change 1 < (a k).gcd (a (k + 2)) at hg
    have h₁ := hp.2 _ (Nat.gcd_dvd_left (a k) (a (k + 2)))
    have h₂ := hq.2 _ (Nat.gcd_dvd_right (a k) (a (k + 2)))
    have hval : a k = a (k + 2) := by omega
    have := ha.injective hval
    omega

theorem every_even {a : Nat → Nat} (ha : Rule a) (v : Nat) (hv : 0 < v) (hd : 2 ∣ v) :
    ∃ i, a i = v := by
  by_cases he : ∃ i, a i = v
  · exact he
  · obtain ⟨N, hN⟩ := eventually_gt ha.injective v
    obtain ⟨n, hn, hdiv⟩ := even_recurs ha (max 3 N)
    obtain ⟨j, hj, _, hmin⟩ := ha.choose n (by omega)
    have hpar := hj.parity
    rw [Nat.dvd_iff_mod_eq_zero.mp hdiv] at hpar
    have hdj := Nat.dvd_iff_mod_eq_zero.mpr hpar
    have hs := hmin v hv (gcd_gt_of_dvd (by decide : 1 < 2) hv hdj hd)
      (fun k _ hk => he ⟨k, hk⟩)
    have := hN (n + 1) (by omega)
    omega

theorem exists_minimum (Q : Nat → Prop) (h : ∃ n, Q n) :
    ∃ n, Q n ∧ ∀ i < n, ¬ Q i := by
  have step (n : Nat) : Q n → ∃ m, Q m ∧ ∀ i < m, ¬ Q i := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases he : ∃ i < n, Q i
      · obtain ⟨i, hi, hq⟩ := he
        exact ih i hi hq
      · exact ⟨n, hn, fun i hi hq => he ⟨i, hi, hq⟩⟩
  obtain ⟨n, hn⟩ := h
  exact step n hn

/-- Every positive integer appears in a sequence following A373860. -/
theorem surjective_positive {a : Nat → Nat} (ha : Rule a) (v : Nat) (hv : 0 < v) :
    ∃ i, a i = v := by
  by_cases he : ∃ i, a i = v
  · exact he
  · have hv1 : v ≠ 1 := fun h => he ⟨0, ha.first.trans h.symm⟩
    obtain ⟨p, hp, hpd⟩ := prime_factor (show 1 < v by omega)
    obtain ⟨N, hN⟩ := eventually_gt ha.injective v
    obtain ⟨C, hC⟩ := prefix_bound a (max 3 N)
    let x := 2 * p * (C + 1)
    have hpgt := hp.1
    have hxpos : 0 < x := Nat.mul_pos (by omega) (by omega)
    have hxlarge : C < x := by
      have h := Nat.mul_le_mul_right (C + 1) (show 1 ≤ 2 * p by omega)
      rw [Nat.one_mul] at h
      change C < 2 * p * (C + 1)
      omega
    have hx2 : 2 ∣ x := Nat.dvd_trans (Nat.dvd_mul_right 2 p) (Nat.dvd_mul_right _ _)
    have hxp : p ∣ x := Nat.dvd_trans (Nat.dvd_mul_left p 2) (Nat.dvd_mul_right _ _)
    obtain ⟨j, hj⟩ := every_even ha x hxpos hx2
    have hjN : max 3 N ≤ j := by
      by_cases hj' : j < max 3 N
      · have := hC j hj'
        omega
      · omega
    obtain ⟨n, hn, hleast⟩ := exists_minimum (fun i => j < i ∧ 2 ∣ a i) (by
      obtain ⟨i, hi, hdi⟩ := even_recurs ha (j + 1)
      exact ⟨i, by omega, hdi⟩)
    have hjr : Reference a n j := ⟨hn.1, by
      rw [Nat.dvd_iff_mod_eq_zero.mp (hj.symm ▸ hx2), Nat.dvd_iff_mod_eq_zero.mp hn.2],
      fun i hi hi' hpar => hleast i hi' ⟨hi, Nat.dvd_iff_mod_eq_zero.mpr
        (hpar.trans (Nat.dvd_iff_mod_eq_zero.mp hn.2))⟩⟩
    obtain ⟨r, hr, _, hmin⟩ := ha.choose n (by have := hn.1; omega)
    have heq := hr.unique hjr
    subst r
    have hs := hmin v hv (gcd_gt_of_dvd hpgt hv (hj.symm ▸ hxp) hpd)
      (fun i _ hi => he ⟨i, hi⟩)
    have := hN (n + 1) (by have := hn.1; omega)
    omega

end A373860Surjectivity

#print axioms A373860Surjectivity.even_recurs
#print axioms A373860Surjectivity.unique
#print axioms A373860Surjectivity.surjective_positive
