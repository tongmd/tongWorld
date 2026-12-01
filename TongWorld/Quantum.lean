import Mathlib

/-! # Quantum-information and geometric modules
Finite reflection positivity, predictive overlap, an information-causality
corollary, and the Hermitian-cone algebra. These results are not a proof that
all observer-supporting worlds are quantum mechanical. -/

namespace TongWorld
open scoped BigOperators

/-- Finite reflection positivity: the kernel is a positive mixture of outer
products of conditional expectations, with real-valued test functions. -/
theorem reflection_positive {B X : Type*} [Fintype B] [Fintype X]
    (w : B → ℝ) (cond : B → X → ℝ) (f : X → ℝ)
    (hw : ∀ b, 0 ≤ w b) :
    0 ≤ ∑ b, w b * (∑ x, cond b x * f x) ^ 2 := by
  exact Finset.sum_nonneg (fun b _ => mul_nonneg (hw b) (sq_nonneg _))

/-- Factorization of a conditional-product kernel's real quadratic form. -/
theorem conditional_product_factorization {X : Type*} [Fintype X]
    (c f : X → ℝ) :
    (∑ x, ∑ y, (c x * c y) * (f x * f y)) = (∑ x, c x * f x) ^ 2 := by
  calc
    _ = ∑ x, ∑ y, (c x * f x) * (c y * f y) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (∑ x, c x * f x) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, pow_two]

/-- Binary nonorthogonal signal states are normalized. -/
theorem binary_signal_norm (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    Real.sqrt p ^ 2 + Real.sqrt (1 - p) ^ 2 = 1 := by
  rw [Real.sq_sqrt hp, Real.sq_sqrt (sub_nonneg.mpr hq)]
  ring

/-- Their overlap is the square-root fidelity of the two output distributions. -/
theorem binary_signal_overlap (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    Real.sqrt p * Real.sqrt (1 - p) + Real.sqrt (1 - p) * Real.sqrt p =
      2 * Real.sqrt (p * (1 - p)) := by
  rw [Real.sqrt_mul hp]
  ring

/-- Bernoulli growth lower bound, used to exclude a uniformly bounded base > 1. -/
theorem bernoulli_growth (r : ℝ) (hr : 1 ≤ r) (n : ℕ) :
    1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hp : 0 ≤ r := by linarith
      have hm := mul_le_mul_of_nonneg_right ih hp
      rw [pow_succ]
      push_cast
      calc
        1 + ((n : ℝ) + 1) * (r - 1) ≤ (1 + (n : ℝ) * (r - 1)) * r := by
          have hn : 0 ≤ (n : ℝ) := by positivity
          have hs := mul_nonneg hn (sq_nonneg (r - 1))
          nlinarith only [hs]
        _ ≤ r ^ n * r := hm

/-- Uniform boundedness of all nonnegative integer powers forces base ≤ 1. -/
theorem base_le_one_of_uniform_bound (r C : ℝ) (h : ∀ n : ℕ, r ^ n ≤ C) : r ≤ 1 := by
  by_contra! hr
  have hd : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (r - 1))
  have hm := (div_lt_iff₀ hd).mp hn
  have hb := bernoulli_growth r hr.le n
  linarith [h n]

/-- The algebraic conclusion of the information-causality argument. The uniform
power bound is its premise; the random-access protocol and entropy inequality
are not formalized here. -/
theorem information_causality_bound (E C : ℝ)
    (h : ∀ k : ℕ, (2 * E ^ 2) ^ k ≤ C) : 2 * E ^ 2 ≤ 1 :=
  base_le_one_of_uniform_bound _ _ h

/-- The corresponding squared CHSH bound, i.e. |CHSH| ≤ 2√2. -/
theorem chsh_squared_bound (E C : ℝ)
    (h : ∀ k : ℕ, (2 * E ^ 2) ^ k ≤ C) : (4 * E) ^ 2 ≤ 8 := by
  nlinarith [information_causality_bound E C h]

/-- Real-coordinate expansion of the determinant of a Hermitian two-by-two
matrix [[t+z, x-iy], [x+iy, t-z]]. -/
noncomputable def hermitianDet (t x y z : ℝ) : ℝ := (t + z) * (t - z) - (x ^ 2 + y ^ 2)

theorem hermitian_minkowski (t x y z : ℝ) :
    hermitianDet t x y z = t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 := by
  unfold hermitianDet
  ring

/-- Both explicit Hermitian eigenvalues are nonnegative iff the coordinates lie
in the future cone. The eigenvalue formula itself is the stated input. -/
theorem hermitian_eigenvalue_cone (t x y z : ℝ) :
    (0 ≤ t + Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ∧
      0 ≤ t - Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ↔
    Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ t := by
  have hr := Real.sqrt_nonneg (x ^ 2 + y ^ 2 + z ^ 2)
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    constructor <;> linarith

/-- Special linear diagonal congruence in null components preserves determinant. -/
theorem hermitian_null_congruence (a b u v x y : ℝ) (h : a * b = 1) :
    (a * u) * (b * v) - x ^ 2 - y ^ 2 = u * v - x ^ 2 - y ^ 2 := by
  have he : (a * u) * (b * v) = u * v := by
    calc
      _ = (a * b) * (u * v) := by ring
      _ = _ := by rw [h, one_mul]
  rw [he]

/-- For a massless dispersion relation and a positive direction, the phase-speed
ratio is c. The Maxwell equation is not proved by this scalar algebra. -/
theorem massless_speed (ω k c : ℝ) (hk : 0 < k) (hc : 0 ≤ c)
    (hω : 0 ≤ ω) (h : ω ^ 2 = c ^ 2 * k ^ 2) : ω / k = c := by
  have heq : ω ^ 2 = (c * k) ^ 2 := by rw [h]; ring
  have hp : 0 ≤ c * k := mul_nonneg hc hk.le
  have hmul : (ω - c * k) * (ω + c * k) = 0 := by nlinarith [heq]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · apply (div_eq_iff_mul_eq hk.ne').2
    linarith
  · apply (div_eq_iff_mul_eq hk.ne').2
    linarith

end TongWorld
