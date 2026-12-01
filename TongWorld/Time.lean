import Mathlib

/-! # Relational time
Logical order, calibrated clocks, and the scalar rank-selection subproblem.
The existence of a suitable dependency structure is a physical hypothesis. -/

namespace TongWorld

/-- Directed paths indexed by their length, without a primitive clock. -/
inductive DependencyPath {V : Type*} (edge : V → V → Prop) : V → ℕ → Prop where
  | source (v : V) : DependencyPath edge v 0
  | extend {u v : V} {n : ℕ} : DependencyPath edge u n → edge u v →
      DependencyPath edge v (n + 1)

/-- Any feasible logical labeling is at least the length of each dependency path. -/
theorem path_depth_bound {V : Type*} {edge : V → V → Prop}
    (label : V → ℕ) (h : ∀ u v, edge u v → label u + 1 ≤ label v)
    {v : V} {n : ℕ} (p : DependencyPath edge v n) : n ≤ label v := by
  induction p with
  | source v => exact Nat.zero_le _
  | @extend u v n p huv ih =>
      exact le_trans (Nat.succ_le_succ ih) (h u v huv)

/-- A feasible labeling attained by paths is pointwise minimal. In a finite DAG
such a labeling is the longest-path labeling; graph existence is separate. -/
theorem minimal_logical_depth {V : Type*} {edge : V → V → Prop}
    (depth label : V → ℕ)
    (attained : ∀ v, DependencyPath edge v (depth v))
    (feasible : ∀ u v, edge u v → label u + 1 ≤ label v) :
    ∀ v, depth v ≤ label v := by
  intro v
  exact path_depth_bound label feasible (attained v)

/-- Negative log attenuation is additive under positive multiplicative factors. -/
theorem log_clock_additive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    -Real.log (a * b) = -Real.log a + -Real.log b := by
  rw [Real.log_mul ha.ne' hb.ne']
  ring

/-- Repeated factors allow an exactly calibrated scalar clock. -/
theorem repeated_clock (r : ℝ) (n : ℕ) (h : Real.log r ≠ 0) :
    Real.log (r ^ n) / Real.log r = (n : ℝ) := by
  rw [Real.log_pow]
  field_simp [h]

/-- A homogeneous additive-duration coordinate has stationary increments. -/
theorem stationary_increment_additive (f : ℝ → ℝ)
    (h : ∀ x y, f (x + y) - f x = f y - f 0) :
    ∀ x y, f (x + y) - f 0 = (f x - f 0) + (f y - f 0) := by
  intro x y
  linarith [h x y]

/-- A shared clock produces zero 2-by-2 minors (a rank-at-most-one condition). -/
theorem shared_clock_minor {A I : Type*} (rate : A → ℝ) (duration : I → ℝ)
    (M : A → I → ℝ) (h : ∀ a i, M a i = rate a * duration i)
    (a b : A) (i j : I) :
    M a i * M b j - M a j * M b i = 0 := by
  simp only [h]
  ring

/-- Two possible spectral components; retaining exactly the first strictly
minimizes the scalar penalized residual if its value exceeds the penalty and
the second lies below it. This is not a formalization of Eckart--Young. -/
theorem rank_one_threshold (s1 s2 η : ℝ) (h1 : η < s1 ^ 2)
    (h2 : s2 ^ 2 < η) :
    s2 ^ 2 + η < s1 ^ 2 + s2 ^ 2 ∧ s2 ^ 2 + η < 2 * η := by
  constructor <;> linarith

/-- Transient diffusion and stable-orbit assumptions reduce integer candidates
to three spatial dimensions. The hypotheses are not derived from observerhood. -/
theorem three_dimensional_selection (d : ℕ) (h1 : 2 < d) (h2 : d < 4) : d = 3 := by
  omega

end TongWorld
