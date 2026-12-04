import Std

namespace A342645Std

/-- Sum of the values at indices strictly below the given bound. -/
def sum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sum f n + f n

theorem sum_congr_up_to {f g : Nat → Rat} {n : Nat}
    (h : ∀ i < n, f i = g i) : sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_zero_of {f : Nat → Rat} {n : Nat} (h : ∀ i < n, f i = 0) : sum f n = 0 := by
  have hz (k : Nat) : sum (fun _ => 0) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [sum, ih, Rat.zero_add]
  exact (sum_congr_up_to h).trans (hz n)

theorem sum_top {f : Nat → Rat} {n : Nat} (h : ∀ i < n, f i = 0) :
    sum f (n + 1) = f n := by
  rw [sum, sum_zero_of h, Rat.zero_add]

theorem sum_trim {f : Nat → Rat} {m n : Nat} (hmn : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → f i = 0) : sum f n = sum f m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]
  | succ n ih =>
    by_cases he : m = n + 1
    · rw [he]
    · rw [sum, ih (by omega) (fun i hi hi' => h i hi (by omega)), h n (by omega) (by omega)]
      exact Rat.add_zero _

theorem sum_add (f g : Nat → Rat) (n : Nat) :
    sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n with
  | zero => exact (Rat.zero_add 0).symm
  | succ n ih =>
    simp only [sum, ih]
    grind

theorem sum_smul (t : Rat) (f : Nat → Rat) (n : Nat) :
    sum (fun i => t * f i) n = t * sum f n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum, ih, Rat.mul_add]

theorem sum_head (f : Nat → Rat) (n : Nat) :
    sum f (n + 1) = f 0 + sum (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sum]; grind
  | succ n ih =>
    change sum f (n + 1) + f (n + 1) =
      f 0 + (sum (fun i => f (i + 1)) n + f (n + 1))
    rw [ih, Rat.add_assoc]

def factorial : Nat → Rat
  | 0 => 1
  | j + 1 => ((j : Rat) + 1) * factorial j

private theorem factorial_ne (j : Nat) : factorial j ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hnat : 0 < ((j : Rat) + 1) := by
      have he : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by simp [Rat.natCast_add]
      rw [← he]
      exact Rat.natCast_pos.mpr (by omega)
    have hn : (j : Rat) + 1 ≠ 0 := by grind
    intro hz
    have hi := Rat.inv_mul_cancel _ hn
    have hmul := congrArg (fun x : Rat => ((j : Rat) + 1)⁻¹ * x) hz
    simp only [factorial, ← Rat.mul_assoc, hi] at hmul
    exact ih (by simpa using hmul)

/-- The falling factorial, evaluated at a rational argument. -/
def falling (x : Rat) : Nat → Rat
  | 0 => 1
  | j + 1 => falling x j * (x - (j : Rat))

private theorem falling_step (x : Rat) (j : Nat) :
    falling (x + 1) (j + 1) = (x + 1) * falling x j := by
  induction j with
  | zero => simp [falling]; grind
  | succ j ih =>
    simp only [falling, Rat.natCast_add] at *
    change (falling (x + 1) j * (x + 1 - (j : Rat))) * (x + 1 - ((j : Rat) + 1)) =
      (x + 1) * (falling x j * (x - (j : Rat)))
    grind

private theorem falling_self (k : Nat) : falling (k : Rat) k = factorial k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show ((k + 1 : Nat) : Rat) = (k : Rat) + 1 by simp [Rat.natCast_add],
      falling_step, ih, factorial]

private theorem falling_zero_of_lt {k j : Nat} (h : k < j) : falling (k : Rat) j = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij : k < j
    · rw [falling, ih hij, Rat.zero_mul]
    · have he : k = j := by omega
      subst k
      simp [falling]
      grind

/-- The binomial coefficient expressed using its rational polynomial formula. -/
def binom (k j : Nat) : Rat := falling (k : Rat) j / factorial j

@[simp] theorem binom_zero_right (k : Nat) : binom k 0 = 1 := by
  change (1 : Rat) / 1 = 1
  rw [Rat.div_def]
  exact Rat.mul_inv_cancel 1 (by grind)

@[simp] theorem binom_self (k : Nat) : binom k k = 1 := by
  rw [binom, falling_self]
  rw [Rat.div_def, Rat.mul_comm]
  exact Rat.inv_mul_cancel _ (factorial_ne k)

theorem binom_zero_of_lt {k j : Nat} (h : k < j) : binom k j = 0 := by
  rw [binom, falling_zero_of_lt h, Rat.div_def, Rat.zero_mul]

theorem binom_pascal (k j : Nat) :
    binom (k + 1) (j + 1) = binom k (j + 1) + binom k j := by
  rw [binom, binom, binom, show ((k + 1 : Nat) : Rat) = (k : Rat) + 1 by simp [Rat.natCast_add],
    falling_step (k : Rat) j]
  change (((k : Rat) + 1) * falling (k : Rat) j) / factorial (j + 1) =
    (falling (k : Rat) j * ((k : Rat) - (j : Rat))) / factorial (j + 1) +
      falling (k : Rat) j / factorial j
  have hj := factorial_ne j
  have hj' := factorial_ne (j + 1)
  have h₁ := Rat.div_mul_cancel (a := (((k : Rat) + 1) * falling (k : Rat) j)) hj'
  have h₂ := Rat.div_mul_cancel (a := (falling (k : Rat) j * ((k : Rat) - (j : Rat)))) hj'
  have h₃ := Rat.div_mul_cancel (a := falling (k : Rat) j) hj
  have hcancel : Function.Injective (fun x : Rat => x * factorial (j + 1)) := by
    intro x y he
    have hi := Rat.div_mul_cancel (a := 1) hj'
    grind
  apply hcancel
  change (((k : Rat) + 1) * falling (k : Rat) j) / factorial (j + 1) * factorial (j + 1) =
    ((falling (k : Rat) j * ((k : Rat) - (j : Rat))) / factorial (j + 1) +
      falling (k : Rat) j / factorial j) * factorial (j + 1)
  rw [h₁, Rat.add_mul ((falling (k : Rat) j * ((k : Rat) - (j : Rat))) / factorial (j + 1))
    (falling (k : Rat) j / factorial j) (factorial (j + 1)), h₂]
  have ht : (falling (k : Rat) j / factorial j) * factorial (j + 1) =
      (((j : Rat) + 1) * falling (k : Rat) j) := by
    rw [factorial]
    grind
  rw [ht]
  grind


abbrev Series := Nat → Rat

/-- Coefficients of the Euler product truncated after the first m factors. -/
def euler : Nat → Series
  | 0 => fun d => if d = 0 then 1 else 0
  | m + 1 => fun d =>
      euler m d - if m + 1 ≤ d then euler m (d - (m + 1)) else 0

@[simp] theorem euler_zero (m : Nat) : euler m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change euler m 0 - (if m + 1 ≤ 0 then euler m (0 - (m + 1)) else 0) = 1
    rw [if_neg (by omega), ih]
    grind

/-- Coefficient of degree d in the finite logarithmic tail used by the card. -/
def logTail (m d : Nat) : Rat := if d ≤ m then (((d : Rat) + 2)⁻¹) else 0

@[simp] theorem logTail_zero (m : Nat) : logTail m 0 = (2 : Rat)⁻¹ := by
  simp [logTail, Rat.zero_add]

/-- Multiplication by x times the logarithmic tail, on coefficients. -/
def shiftMultiply (m : Nat) (f : Series) : Series
  | 0 => 0
  | d + 1 => sum (fun i => logTail m i * f (d - i)) (d + 1)

theorem shiftMultiply_add (m : Nat) (f g : Series) (d : Nat) :
    shiftMultiply m (fun i => f i + g i) d = shiftMultiply m f d + shiftMultiply m g d := by
  cases d with
  | zero => exact (Rat.zero_add 0).symm
  | succ d =>
    simp only [shiftMultiply, Rat.mul_add, sum_add]

theorem shiftMultiply_smul (m : Nat) (t : Rat) (f : Series) (d : Nat) :
    shiftMultiply m (fun i => t * f i) d = t * shiftMultiply m f d := by
  cases d with
  | zero => simp [shiftMultiply, Rat.mul_zero]
  | succ d =>
    rw [shiftMultiply, shiftMultiply, ← sum_smul]
    apply sum_congr_up_to
    intro i _
    grind

theorem shiftMultiply_sum (m k : Nat) (F : Nat → Series) (d : Nat) :
    shiftMultiply m (fun i => sum (fun j => F j i) k) d =
      sum (fun j => shiftMultiply m (F j) d) k := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => rfl
    | succ d =>
      change sum (fun i => logTail m i * 0) (d + 1) = 0
      exact sum_zero_of (fun i _ => Rat.mul_zero (logTail m i))
  | succ k ih =>
    change shiftMultiply m (fun i => sum (fun j => F j i) k + F k i) d = _
    rw [shiftMultiply_add, ih, sum]

/-- Coefficients of the Euler product multiplied by the indicated power of x L. -/
def purePower (m : Nat) : Nat → Series
  | 0 => euler m
  | k + 1 => shiftMultiply m (purePower m k)

/-- Coefficients of the Euler product multiplied by the indicated power of 1+x L. -/
def mixedPower (m : Nat) : Nat → Series
  | 0 => euler m
  | k + 1 => fun d => mixedPower m k d + shiftMultiply m (mixedPower m k) d

theorem purePower_vanishes (m j d : Nat) (hd : d < j) : purePower m j d = 0 := by
  induction j generalizing d with
  | zero => omega
  | succ j ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [purePower, shiftMultiply]
      apply sum_zero_of
      intro i _
      rw [ih (d - i) (by omega), Rat.mul_zero]

theorem purePower_top (m j : Nat) : purePower m j j = ((2 : Rat)⁻¹) ^ j := by
  induction j with
  | zero => simp [purePower, Rat.pow_zero]
  | succ j ih =>
    rw [purePower, shiftMultiply, sum_head]
    have hz : (sum (fun i => logTail m (i + 1) * purePower m j (j - (i + 1))) j) = 0 := by
      apply sum_zero_of
      intro i hi
      rw [purePower_vanishes m j _ (by omega), Rat.mul_zero]
    rw [hz, Nat.sub_zero, Rat.add_zero, logTail_zero, ih, Rat.pow_succ]
    exact Rat.mul_comm _ _

private theorem sum_binom_pascal (k : Nat) (r : Nat → Rat) :
    sum (fun j => binom k j * r j) (k + 1) +
        sum (fun j => binom k j * r (j + 1)) (k + 1) =
      sum (fun j => binom (k + 1) j * r j) (k + 2) := by
  have h1 : sum (fun j => binom k j * r j) (k + 1) =
      r 0 + sum (fun j => binom k (j + 1) * r (j + 1)) k := by
    rw [sum_head, binom_zero_right, Rat.one_mul]
  have h2 : sum (fun j => binom k j * r (j + 1)) (k + 1) =
      sum (fun j => binom k j * r (j + 1)) k + r (k + 1) := by
    rw [sum, binom_self, Rat.one_mul]
  have h3 : sum (fun j => binom (k + 1) j * r j) (k + 2) =
      (r 0 + sum (fun j => binom (k + 1) (j + 1) * r (j + 1)) k) + r (k + 1) := by
    change sum (fun j => binom (k + 1) j * r j) ((k + 1) + 1) = _
    rw [sum, binom_self, Rat.one_mul, sum_head, binom_zero_right, Rat.one_mul]
  have h4 : sum (fun j => binom (k + 1) (j + 1) * r (j + 1)) k =
      sum (fun j => binom k (j + 1) * r (j + 1)) k +
        sum (fun j => binom k j * r (j + 1)) k := by
    rw [← sum_add]
    apply sum_congr_up_to
    intro j _
    rw [binom_pascal, Rat.add_mul]
  rw [h1, h2, h3, h4]
  grind

theorem mixedPower_expand (m k d : Nat) :
    mixedPower m k d = sum (fun j => binom k j * purePower m j d) (k + 1) := by
  induction k generalizing d with
  | zero => simp [mixedPower, purePower, sum, Rat.one_mul, Rat.zero_add]
  | succ k ih =>
    change mixedPower m k d + shiftMultiply m (mixedPower m k) d = _
    have he : mixedPower m k = (fun i => sum (fun j => binom k j * purePower m j i) (k + 1)) :=
      funext ih
    have hs : shiftMultiply m (mixedPower m k) d =
        sum (fun j => binom k j * purePower m (j + 1) d) (k + 1) := by
      rw [he]
      calc
        _ = sum (fun j => shiftMultiply m (fun i => binom k j * purePower m j i) d) (k + 1) :=
          shiftMultiply_sum m (k + 1) (fun j i => binom k j * purePower m j i) d
        _ = _ := by
          apply sum_congr_up_to
          intro j _
          exact shiftMultiply_smul m (binom k j) (purePower m j) d
    rw [ih d, hs]
    exact sum_binom_pascal k (fun j => purePower m j d)

theorem diagonal_coeff_expand (m k : Nat) :
    mixedPower m k m = sum (fun j => binom k j * purePower m j m) (m + 1) := by
  rw [mixedPower_expand]
  by_cases h : k ≤ m
  · symm
    apply sum_trim (by omega)
    intro j hj _
    rw [binom_zero_of_lt (show k < j by omega), Rat.zero_mul]
  · apply sum_trim (by omega)
    intro j hj _
    rw [purePower_vanishes m j m (by omega), Rat.mul_zero]


/-- A rational polynomial represented by its coefficients and a finite support bound. -/
structure Polynomial where
  bound : Nat
  coeff : Nat → Rat
  above : ∀ i, bound < i → coeff i = 0

def Polynomial.eval (p : Polynomial) (x : Rat) : Rat :=
  sum (fun j => p.coeff j * x ^ j) (p.bound + 1)

def Polynomial.hasLeadingTerm (p : Polynomial) (d : Nat) (c : Rat) : Prop :=
  c ≠ 0 ∧ p.coeff d = c ∧ ∀ j, d < j → p.coeff j = 0

private theorem eval_extend (p : Polynomial) (x : Rat) {d : Nat} (h : p.bound ≤ d) :
    sum (fun j => p.coeff j * x ^ j) (d + 1) = p.eval x := by
  apply sum_trim (by omega)
  intro i hi _
  rw [p.above i (by omega), Rat.zero_mul]

private def const (a : Rat) : Polynomial where
  bound := 0
  coeff i := if i = 0 then a else 0
  above i h := if_neg (by omega)

@[simp] private theorem eval_const (a x : Rat) : (const a).eval x = a := by
  simp [Polynomial.eval, const, sum, Rat.pow_zero, Rat.mul_one, Rat.zero_add]

private def scale (a : Rat) (p : Polynomial) : Polynomial where
  bound := p.bound
  coeff i := a * p.coeff i
  above i h := by rw [p.above i h, Rat.mul_zero]

@[simp] private theorem eval_scale (a : Rat) (p : Polynomial) (x : Rat) :
    (scale a p).eval x = a * p.eval x := by
  unfold Polynomial.eval
  change sum (fun j => (a * p.coeff j) * x ^ j) (p.bound + 1) = _
  simp only [Rat.mul_assoc, sum_smul]

private def shift (f : Series) : Series
  | 0 => 0
  | i + 1 => f i

private def mulLinear (a : Rat) (p : Polynomial) : Polynomial where
  bound := p.bound + 1
  coeff i := (-a) * p.coeff i + shift p.coeff i
  above i h := by
    cases i with
    | zero => omega
    | succ i =>
      simp only [shift, p.above (i + 1) (by omega), p.above i (by omega), Rat.mul_zero,
        Rat.zero_add]

private theorem mulLinear_top (a : Rat) (p : Polynomial) :
    (mulLinear a p).coeff (p.bound + 1) = p.coeff p.bound := by
  change (-a) * p.coeff (p.bound + 1) + p.coeff p.bound = _
  rw [p.above _ (by omega), Rat.mul_zero, Rat.zero_add]

private theorem eval_mulLinear (a : Rat) (p : Polynomial) (x : Rat) :
    (mulLinear a p).eval x = (x - a) * p.eval x := by
  change sum (fun i => ((-a) * p.coeff i + shift p.coeff i) * x ^ i) (p.bound + 1 + 1) = _
  simp only [Rat.add_mul, Rat.mul_assoc, sum_add, sum_smul]
  rw [eval_extend p x (show p.bound ≤ p.bound + 1 by omega)]
  rw [sum_head]
  change (-a) * p.eval x + (0 * x ^ 0 +
      sum (fun i => p.coeff i * x ^ (i + 1)) (p.bound + 1)) = _
  rw [Rat.zero_mul, Rat.zero_add]
  have hx : sum (fun i => p.coeff i * x ^ (i + 1)) (p.bound + 1) = x * p.eval x := by
    rw [Polynomial.eval, ← sum_smul]
    apply sum_congr_up_to
    intro i _
    rw [Rat.pow_succ]
    grind
  rw [hx]
  grind

private def mulFalling (c : Rat) (p : Polynomial) : Nat → Polynomial
  | 0 => p
  | j + 1 => mulLinear (c + (j : Rat)) (mulFalling c p j)

private theorem mulFalling_bound (c : Rat) (p : Polynomial) (j : Nat) :
    (mulFalling c p j).bound = p.bound + j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [mulFalling, mulLinear, ih]; omega

private theorem mulFalling_top (c : Rat) (p : Polynomial) (j : Nat) :
    (mulFalling c p j).coeff (p.bound + j) = p.coeff p.bound := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [mulFalling, Nat.add_succ, ← mulFalling_bound c p j, mulLinear_top,
      mulFalling_bound, ih]

private theorem eval_mulFalling (c : Rat) (p : Polynomial) (j : Nat) (x : Rat) :
    (mulFalling c p j).eval x = p.eval x * falling (x - c) j := by
  induction j with
  | zero => simp [mulFalling, falling, Rat.mul_one]
  | succ j ih =>
    rw [mulFalling, eval_mulLinear, ih, falling]
    grind

private theorem sum_swap (f : Nat → Nat → Rat) (m n : Nat) :
    sum (fun i => sum (f i) m) n = sum (fun j => sum (fun i => f i j) n) m := by
  induction n with
  | zero =>
    change 0 = sum (fun _ => 0) m
    exact (sum_zero_of (fun _ _ => rfl)).symm
  | succ n ih =>
    change sum (fun i => sum (f i) m) n + sum (f n) m =
      sum (fun j => sum (fun i => f i j) n + f n j) m
    rw [sum_add, ih]

private def polySum (m : Nat) (p : Nat → Polynomial) (h : ∀ j ≤ m, (p j).bound ≤ m) : Polynomial where
  bound := m
  coeff i := sum (fun j => (p j).coeff i) (m + 1)
  above i hi := sum_zero_of (fun j hj => (p j).above i (by have := h j (by omega); omega))

private theorem eval_polySum (m : Nat) (p : Nat → Polynomial) (h : ∀ j ≤ m, (p j).bound ≤ m)
    (x : Rat) : (polySum m p h).eval x = sum (fun j => (p j).eval x) (m + 1) := by
  change sum (fun i => sum (fun j => (p j).coeff i) (m + 1) * x ^ i) (m + 1) = _
  have hmul (i : Nat) : sum (fun j => (p j).coeff i) (m + 1) * x ^ i =
      sum (fun j => (p j).coeff i * x ^ i) (m + 1) := by
    rw [Rat.mul_comm _ (x ^ i), ← sum_smul]
    apply sum_congr_up_to
    intro j _
    exact Rat.mul_comm _ _
  simp only [hmul]
  rw [sum_swap (fun i j => (p j).coeff i * x ^ i)]
  apply sum_congr_up_to
  intro j hj
  exact eval_extend (p j) x (h j (by omega))

private def summand (m j : Nat) : Polynomial :=
  scale (purePower m j m / factorial j) (mulFalling (m : Rat) (const 1) j)

private theorem summand_bound (m j : Nat) : (summand m j).bound = j := by
  change (mulFalling (m : Rat) (const 1) j).bound = j
  rw [mulFalling_bound]
  exact Nat.zero_add _

private def inner (m : Nat) : Polynomial :=
  polySum m (summand m) (fun j hj => (summand_bound m j).symm ▸ hj)

def diagonalPolynomial (m : Nat) : Polynomial :=
  mulFalling 0 (inner m) m

private theorem summand_top (m j : Nat) : (summand m j).coeff j = purePower m j m / factorial j := by
  change (purePower m j m / factorial j) *
    (mulFalling (m : Rat) (const 1) j).coeff j = _
  have htop := mulFalling_top (m : Rat) (const 1) j
  change (mulFalling (m : Rat) (const 1) j).coeff (0 + j) = 1 at htop
  rw [Nat.zero_add] at htop
  rw [htop, Rat.mul_one]

private theorem inner_top (m : Nat) : (inner m).coeff m = ((2 : Rat)⁻¹) ^ m / factorial m := by
  change sum (fun j => (summand m j).coeff m) (m + 1) = _
  rw [sum_top (fun j hj => (summand m j).above m (by rwa [summand_bound])),
    summand_top, purePower_top]

/-- The exact finite coefficient formula for the A342645 triangle. -/
def triangle (n k : Nat) : Rat :=
  if k ≤ n then falling (n : Rat) (n - k) * mixedPower (n - k) k (n - k) else 0

theorem diag_eval (m n : Nat) (h : m ≤ n) :
    (diagonalPolynomial m).eval (n : Rat) = triangle n (n - m) := by
  have hsub : ((n - m : Nat) : Rat) = (n : Rat) - (m : Rat) := by
    have he : n - m + m = n := by omega
    have he' := congrArg (fun t : Nat => (t : Rat)) he
    rw [Rat.natCast_add] at he'
    grind
  have h0 : (n : Rat) - 0 = (n : Rat) := by grind
  rw [diagonalPolynomial, eval_mulFalling, h0, triangle, if_pos (by omega),
    show n - (n - m) = m by omega, diagonal_coeff_expand]
  unfold inner
  rw [eval_polySum]
  rw [Rat.mul_comm]
  congr 1
  apply sum_congr_up_to
  intro j _
  rw [summand, eval_scale, eval_mulFalling, eval_const, Rat.one_mul, binom, hsub]
  simp only [Rat.div_def]
  grind


private theorem inv_pow (x : Rat) (m : Nat) : (x ^ m)⁻¹ = (x⁻¹) ^ m := by
  induction m with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; grind
  | succ m ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.inv_mul_rev, ih, Rat.mul_comm]

private theorem two_pow_ne (m : Nat) : (2 : Rat) ^ m ≠ 0 := by
  induction m with
  | zero => rw [Rat.pow_zero]; grind
  | succ m ih => rw [Rat.pow_succ]; exact fun h => (Rat.mul_eq_zero.mp h).elim ih (by grind)

private theorem coefficient_nonzero (m : Nat) : (((2 : Rat) ^ m) * factorial m)⁻¹ ≠ 0 := by
  have hp := two_pow_ne m
  have hf := factorial_ne m
  have hb : ((2 : Rat) ^ m) * factorial m ≠ 0 := fun h => (Rat.mul_eq_zero.mp h).elim hp hf
  have hi := Rat.inv_mul_cancel _ hb
  grind

theorem diagonal_hasLeadingTerm (m : Nat) :
    (diagonalPolynomial m).hasLeadingTerm (2 * m) (((2 : Rat) ^ m * factorial m)⁻¹) := by
  have hb : (diagonalPolynomial m).bound = 2 * m := by
    rw [diagonalPolynomial, mulFalling_bound]
    change m + m = 2 * m
    omega
  have hc : (diagonalPolynomial m).coeff (2 * m) = ((2 : Rat)⁻¹) ^ m / factorial m := by
    change (mulFalling 0 (inner m) m).coeff (2 * m) = _
    have he : 2 * m = (inner m).bound + m := by change 2 * m = m + m; omega
    rw [he, mulFalling_top]
    exact inner_top m
  refine ⟨coefficient_nonzero m, ?_, fun j hj => (diagonalPolynomial m).above j (by rwa [hb])⟩
  rw [hc, Rat.div_def, ← inv_pow, Rat.inv_mul_rev, Rat.mul_comm]

/-- The degree and leading coefficient claim, in a finite rational
polynomial representation. The evaluation index ranges over every n at least m. -/
theorem main : ∀ m : Nat, ∃ p : Polynomial,
    p.hasLeadingTerm (2 * m) (((2 : Rat) ^ m * factorial m)⁻¹) ∧
      ∀ n : Nat, m ≤ n → p.eval (n : Rat) = triangle n (n - m) := by
  exact fun m => ⟨diagonalPolynomial m, diagonal_hasLeadingTerm m, diag_eval m⟩

#print axioms diag_eval
#print axioms main

end A342645Std
