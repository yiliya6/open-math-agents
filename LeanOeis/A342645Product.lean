import LeanOeis.A342645Std
import LeanOeis.A196750Factorial

namespace A342645Std

/-- The usual coefficient convolution for multiplication. -/
def convolution (f g : Series) (d : Nat) : Rat :=
  sum (fun i => f i * g (d - i)) (d + 1)

theorem convolution_finite {f g : Series} {a b : Nat}
    (hf : ∀ i, a < i → f i = 0) (hg : ∀ i, b < i → g i = 0) {d : Nat}
    (hd : a + b < d) : convolution f g d = 0 := by
  apply sum_zero_of
  intro i _
  by_cases hi : a < i
  · rw [hf i hi, Rat.zero_mul]
  · rw [hg (d - i) (by omega), Rat.mul_zero]

private theorem sum_rmul (f : Nat → Rat) (t : Rat) (n : Nat) :
    sum (fun i => f i * t) n = sum f n * t := by
  rw [Rat.mul_comm (sum f n) t, ← sum_smul]
  exact sum_congr_up_to (fun i _ => Rat.mul_comm _ _)

private theorem sum_reverse (f : Nat → Rat) (n : Nat) :
    sum f (n + 1) = sum (fun i => f (n - i)) (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : sum (fun i => f (n + 1 - (i + 1))) (n + 1) =
        sum (fun i => f (n - i)) (n + 1) := by
      apply sum_congr_up_to
      intro i _
      rw [show n + 1 - (i + 1) = n - i by omega]
    change sum f (n + 1) + f (n + 1) = _
    rw [sum_head (fun i => f (n + 1 - i)), he, ← ih, Nat.sub_zero,
      Rat.add_comm (f (n + 1))]

theorem convolution_comm (f g : Series) (d : Nat) :
    convolution f g d = convolution g f d := by
  unfold convolution
  rw [sum_reverse (fun i => f i * g (d - i))]
  apply sum_congr_up_to
  intro i hi
  rw [show d - (d - i) = i by omega, Rat.mul_comm]

private theorem triangular_sum (f : Nat → Nat → Rat) (d : Nat) :
    sum (fun l => sum (fun i => f i (l - i)) (l + 1)) (d + 1) =
      sum (fun i => sum (f i) (d - i + 1)) (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change sum (fun l => sum (fun i => f i (l - i)) (l + 1)) (d + 1) +
      sum (fun i => f i (d + 1 - i)) (d + 2) =
        sum (fun i => sum (f i) (d + 1 - i + 1)) (d + 1) +
          sum (f (d + 1)) (d + 1 - (d + 1) + 1)
    have hr : sum (fun i => sum (f i) (d + 1 - i + 1)) (d + 1) =
        sum (fun i => sum (f i) (d - i + 1)) (d + 1) +
          sum (fun i => f i (d + 1 - i)) (d + 1) := by
      rw [← sum_add]
      apply sum_congr_up_to
      intro i hi
      rw [show d + 1 - i + 1 = (d - i + 1) + 1 by omega, sum,
        show d - i + 1 = d + 1 - i by omega]
    rw [ih, hr]
    have hz : sum (f (d + 1)) (d + 1 - (d + 1) + 1) = f (d + 1) 0 := by
      simp [sum, Rat.zero_add]
    rw [hz]
    change _ + (sum (fun i => f i (d + 1 - i)) (d + 1) + f (d + 1) (d + 1 - (d + 1))) = _
    rw [Nat.sub_self, Rat.add_assoc]

theorem convolution_assoc (f g h : Series) (d : Nat) :
    convolution (convolution f g) h d = convolution f (convolution g h) d := by
  let F (i j : Nat) : Rat := f i * g j * h (d - (i + j))
  calc
    _ = sum (fun l => sum (fun i => F i (l - i)) (l + 1)) (d + 1) := by
      apply sum_congr_up_to
      intro l _
      change sum (fun i => f i * g (l - i)) (l + 1) * h (d - l) = _
      rw [← sum_rmul]
      apply sum_congr_up_to
      intro i hi
      simp [F, show i + (l - i) = l by omega]
    _ = sum (fun i => sum (F i) (d - i + 1)) (d + 1) := triangular_sum F d
    _ = _ := by
      apply sum_congr_up_to
      intro i _
      change _ = f i * sum (fun j => g j * h (d - i - j)) (d - i + 1)
      rw [← sum_smul]
      apply sum_congr_up_to
      intro j _
      simp [F, Rat.mul_assoc, Nat.sub_sub]

def unitSeries (d : Nat) : Rat := if d = 0 then 1 else 0

private theorem convolution_unit (f : Series) (d : Nat) : convolution unitSeries f d = f d := by
  unfold convolution
  rw [sum_head]
  have hz : sum (fun i => unitSeries (i + 1) * f (d - (i + 1))) d = 0 := by
    apply sum_zero_of
    intro i _
    simp [unitSeries, Rat.zero_mul]
  rw [hz, unitSeries, if_pos rfl, Nat.sub_zero, Rat.one_mul, Rat.add_zero]

def shiftSeries (f : Series) : Series
  | 0 => 0
  | d + 1 => f d

private theorem convolution_shift (f g : Series) (d : Nat) :
    convolution (shiftSeries f) g d = shiftSeries (convolution f g) d := by
  cases d with
  | zero => simp [convolution, shiftSeries, sum, Rat.zero_mul, Rat.zero_add]
  | succ d =>
    unfold convolution
    rw [sum_head]
    simp only [shiftSeries, Rat.zero_mul, Rat.zero_add]
    apply sum_congr_up_to
    intro i _
    rw [show d + 1 - (i + 1) = d - i by omega]

def monomialSeries : Nat → Series
  | 0 => unitSeries
  | e + 1 => shiftSeries (monomialSeries e)

private theorem convolution_monomial (e : Nat) (f : Series) (d : Nat) :
    convolution (monomialSeries e) f d = if e ≤ d then f (d - e) else 0 := by
  induction e generalizing d with
  | zero => simp [monomialSeries, convolution_unit]
  | succ e ih =>
    rw [monomialSeries, convolution_shift]
    cases d with
    | zero => simp [shiftSeries]
    | succ d =>
      change convolution (monomialSeries e) f d = _
      rw [ih]
      simp [show (e + 1 ≤ d + 1) ↔ e ≤ d by omega, show d + 1 - (e + 1) = d - e by omega]

private theorem convolution_add (f g h : Series) (d : Nat) :
    convolution (fun i => f i + g i) h d = convolution f h d + convolution g h d := by
  simp only [convolution, Rat.add_mul, sum_add]

private theorem convolution_sub (f g h : Series) (d : Nat) :
    convolution (fun i => f i - g i) h d = convolution f h d - convolution g h d := by
  simp only [Rat.sub_eq_add_neg]
  rw [convolution_add]
  have he : convolution (fun i => -g i) h d = -convolution g h d := by
    unfold convolution
    calc
      _ = sum (fun i => (-1 : Rat) * (g i * h (d - i))) (d + 1) := by
        apply sum_congr_up_to
        intro i _
        grind
      _ = _ := by
        rw [sum_smul]
        grind
  rw [he]

/-- Product of the first m factors 1-x^i in coefficient form. -/
def eulerProduct : Nat → Series
  | 0 => unitSeries
  | m + 1 => convolution (fun i => unitSeries i - monomialSeries (m + 1) i) (eulerProduct m)

theorem euler_product_eq (m : Nat) : eulerProduct m = euler m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext d
    change convolution (fun i => unitSeries i - monomialSeries (m + 1) i) (eulerProduct m) d =
      euler m d - (if m + 1 ≤ d then euler m (d - (m + 1)) else 0)
    rw [ih, convolution_sub, convolution_unit, convolution_monomial]

/-- A natural power computed by polynomial coefficient convolution. -/
def seriesPower (b : Series) : Nat → Series
  | 0 => unitSeries
  | k + 1 => convolution b (seriesPower b k)

def logarithmicFactor (m : Nat) : Series :=
  fun i => unitSeries i + shiftSeries (logTail m) i

theorem mixedPower_eq_product (m k : Nat) :
    mixedPower m k = convolution (eulerProduct m) (seriesPower (logarithmicFactor m) k) := by
  induction k with
  | zero =>
    funext d
    change euler m d = convolution (eulerProduct m) unitSeries d
    rw [convolution_comm, convolution_unit, euler_product_eq]
  | succ k ih =>
    funext d
    have hstep :
        convolution (logarithmicFactor m) (mixedPower m k) d =
          mixedPower m k d + shiftMultiply m (mixedPower m k) d := by
      unfold logarithmicFactor
      rw [convolution_add, convolution_unit, convolution_shift]
      rfl
    change mixedPower m k d + shiftMultiply m (mixedPower m k) d =
      convolution (eulerProduct m)
        (convolution (logarithmicFactor m) (seriesPower (logarithmicFactor m) k)) d
    rw [← hstep, ih]
    let B := logarithmicFactor m
    let E := eulerProduct m
    let P := seriesPower B k
    change convolution B (convolution E P) d = convolution E (convolution B P) d
    rw [← convolution_assoc B E P d, ← convolution_assoc E B P d]
    have he : convolution B E = convolution E B := funext (convolution_comm B E)
    rw [he]

/-- The descending factorial on natural-number arguments. -/
def descFactorial (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => descFactorial n k * (n - k)

theorem cast_descFactorial (n k : Nat) (hk : k ≤ n) :
    (descFactorial n k : Rat) = falling (n : Rat) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [descFactorial, Rat.natCast_mul, ih (by omega), falling]
    have he : n - k + k = n := by omega
    have hcast := congrArg (fun x : Nat => (x : Rat)) he
    rw [Rat.natCast_add] at hcast
    grind

theorem cast_factorial (m : Nat) : (A196750Factorial.factorial m : Rat) = factorial m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [A196750Factorial.factorial, factorial, Rat.natCast_mul, Rat.natCast_add, ih]
    rfl

/-- The card formula using the Euler product and the power of 1+x L. -/
def productTriangle (n k : Nat) : Rat :=
  if k ≤ n then (descFactorial n (n - k) : Rat) *
      convolution (eulerProduct (n - k)) (seriesPower (logarithmicFactor (n - k)) k) (n - k)
  else 0

theorem triangle_eq_product (n k : Nat) : triangle n k = productTriangle n k := by
  simp only [triangle, productTriangle, mixedPower_eq_product, cast_descFactorial n (n - k)
    (Nat.sub_le _ _)]

/-- The degree and leading coefficient claim for the original finite product formula. -/
theorem product_main : ∀ m : Nat, ∃ p : Polynomial,
    p.hasLeadingTerm (2 * m) (((2 : Rat) ^ m * (A196750Factorial.factorial m : Rat))⁻¹) ∧
      ∀ n : Nat, m ≤ n → p.eval (n : Rat) = productTriangle n (n - m) := by
  intro m
  obtain ⟨p, hdegree, hvalues⟩ := main m
  exact ⟨p, by simpa only [cast_factorial] using hdegree, fun n hn => (hvalues n hn).trans (triangle_eq_product n (n - m))⟩

/-- Selected coefficients in the original OEIS table. -/
theorem oeis_examples :
    productTriangle 2 0 = -2 ∧ productTriangle 4 3 = 2 ∧
      productTriangle 5 3 = -15 ∧ productTriangle 6 4 = -5 := by
  decide +kernel

#print axioms oeis_examples
#print axioms triangle_eq_product
#print axioms product_main

end A342645Std
