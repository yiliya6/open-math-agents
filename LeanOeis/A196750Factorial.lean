import Std

namespace A196750Factorial

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

private theorem binomial_zero_above (n k : Nat) (h : n < k) : binomial n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp [binomial] at *
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [binomial, ih k (by omega), ih (k + 1) (by omega), Nat.add_zero]

private theorem binomial_diagonal (n : Nat) : binomial n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binomial, ih, binomial_zero_above n (n + 1) (by omega), Nat.add_zero]

private theorem binomial_identity (n k : Nat) (h : k ≤ n) :
    binomial n k * factorial k * factorial (n - k) = factorial n := by
  induction n generalizing k with
  | zero =>
    have he : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => simp [binomial, factorial]
    | succ k =>
      by_cases hk : k = n
      · subst k
        rw [binomial_diagonal, Nat.sub_self, factorial, Nat.one_mul, Nat.mul_one]
      · have hlt : k < n := by omega
        have hA := ih k (by omega)
        have hB := ih (k + 1) (by omega)
        have hs : n - k = (n - (k + 1)) + 1 := by omega
        have hs' : n + 1 - (k + 1) = n - k := by omega
        rw [binomial, hs']
        calc
          (binomial n k + binomial n (k + 1)) * factorial (k + 1) * factorial (n - k) =
              (k + 1) * (binomial n k * factorial k * factorial (n - k)) +
              (n - k) * (binomial n (k + 1) * factorial (k + 1) * factorial (n - (k + 1))) := by
            have ha : factorial (k + 1) = (k + 1) * factorial k := rfl
            have hb : factorial (n - k) = (n - k) * factorial (n - (k + 1)) := by
              calc
                factorial (n - k) = factorial ((n - (k + 1)) + 1) := congrArg factorial hs
                _ = ((n - (k + 1)) + 1) * factorial (n - (k + 1)) := rfl
                _ = _ := by rw [← hs]
            rw [Nat.add_mul, Nat.add_mul]
            congr 1
            · rw [ha]
              grind
            · rw [hb]
              grind
          _ = factorial (n + 1) := by
            rw [hA, hB, ← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]
            rfl

def swing (k : Nat) : Nat := factorial k / (factorial (k / 2) * factorial (k / 2))

theorem denominator_even_dvd (n : Nat) :
    factorial n * factorial n ∣ factorial (2 * n) := by
  have he := binomial_identity (2 * n) n (by omega)
  rw [show 2 * n - n = n by omega] at he
  exact ⟨binomial (2 * n) n, by grind⟩

theorem swing_even_product (n : Nat) :
    factorial n * factorial n * swing (2 * n) = factorial (2 * n) := by
  unfold swing
  rw [show 2 * n / 2 = n by omega, Nat.mul_div_cancel' (denominator_even_dvd n)]

theorem swing_odd (n : Nat) : swing (2 * n + 1) = (2 * n + 1) * swing (2 * n) := by
  unfold swing
  rw [show (2 * n + 1) / 2 = n by omega, show 2 * n / 2 = n by omega, factorial]
  exact Nat.mul_div_assoc _ (denominator_even_dvd n)

theorem swing_even_pos (n : Nat) : 0 < swing (2 * n) := by
  have ha := factorial_pos (2 * n)
  have hb := swing_even_product n
  by_cases hn : swing (2 * n) = 0
  · rw [hn, Nat.mul_zero] at hb
    omega
  · omega

end A196750Factorial

#print axioms A196750Factorial.swing_even_product
#print axioms A196750Factorial.swing_odd
