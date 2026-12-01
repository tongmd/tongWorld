import Mathlib

/-! # Causal geometry
Exact reachability for a static nearest-neighbor dependency lattice, the
order/volume reconstruction in null coordinates, and proper-interval algebra.
The continuum and physical-coordinate identification remain explicit assumptions. -/

namespace TongWorld

/-- Net displacement after a path of n local dependencies on a static lattice. -/
inductive Reach : ℕ → ℤ → Prop where
  | zero : Reach 0 0
  | stay {n : ℕ} {j : ℤ} : Reach n j → Reach (n + 1) j
  | left {n : ℕ} {j : ℤ} : Reach n j → Reach (n + 1) (j - 1)
  | right {n : ℕ} {j : ℤ} : Reach n j → Reach (n + 1) (j + 1)

/-- Local dependency edges cannot exceed the unit causal cone. -/
theorem reach_bound {n : ℕ} {j : ℤ} (h : Reach n j) :
    -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ) := by
  induction h with
  | zero => norm_num
  | stay h ih => constructor <;> omega
  | left h ih => constructor <;> omega
  | right h ih => constructor <;> omega

/-- Every displacement inside the cone is realizable by an admissible path. -/
theorem reach_complete (n : ℕ) (j : ℤ)
    (hl : -(n : ℤ) ≤ j) (hr : j ≤ (n : ℤ)) : Reach n j := by
  induction n generalizing j with
  | zero =>
      have hj : j = 0 := by omega
      subst j
      exact Reach.zero
  | succ n ih =>
      by_cases hj : 0 < j
      · have h := Reach.right (ih (j - 1) (by omega) (by omega))
        have heq : j - 1 + 1 = j := by omega
        simpa only [heq] using h
      · by_cases hk : j < 0
        · have h := Reach.left (ih (j + 1) (by omega) (by omega))
          have heq : j + 1 - 1 = j := by omega
          simpa only [heq] using h
        · exact Reach.stay (ih j (by omega) (by omega))

theorem reach_iff (n : ℕ) (j : ℤ) :
    Reach n j ↔ -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ) := by
  constructor
  · exact reach_bound
  · rintro ⟨hl, hr⟩
    exact reach_complete n j hl hr

/-- The dependency cone is the product order in null coordinates. -/
theorem null_order (t x : ℝ) :
    (-t ≤ x ∧ x ≤ t) ↔ (0 ≤ t + x ∧ 0 ≤ t - x) := by
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- In null coordinates the diamond area determines the Lorentzian quadratic form. -/
theorem diamond_interval (t x : ℝ) :
    (t + x) * (t - x) = t ^ 2 - x ^ 2 := by ring

/-- A separated, orientation-preserving signed rectangle-area symmetry is affine.
The reduction of general order automorphisms to separated maps is not assumed
proved here; it is the geometric step in the paper. -/
theorem separable_volume_rigidity (f g : ℝ → ℝ)
    (hp : 0 < f 1 - f 0)
    (h : ∀ u v : ℝ, (f u - f 0) * (g v - g 0) = u * v) :
    ∃ a : ℝ, 0 < a ∧ (∀ u, f u = f 0 + a * u) ∧
      (∀ v, g v = g 0 + v / a) := by
  let a : ℝ := f 1 - f 0
  have ha : 0 < a := hp
  have hgv : ∀ v, g v - g 0 = v / a := by
    intro v
    apply (eq_div_iff ha.ne').2
    have hv := h 1 v
    change a * (g v - g 0) = 1 * v at hv
    calc
      (g v - g 0) * a = a * (g v - g 0) := mul_comm _ _
      _ = 1 * v := hv
      _ = v := one_mul _
  refine ⟨a, ha, ?_, ?_⟩
  · intro u
    have hu := h u 1
    rw [hgv 1, mul_one] at hu
    have hx : f u - f 0 = a * u := by
      have he := congrArg (fun x : ℝ => x * a) hu
      calc
        f u - f 0 = ((f u - f 0) * (1 / a)) * a := by
          field_simp [ha.ne']
          <;> ring
        _ = u * a := he
        _ = a * u := mul_comm _ _
    linarith
  · intro v
    linarith [hgv v]

/-- Product-preserving scalings preserve the causal interval. -/
theorem null_scaling_invariant (a b u v : ℝ) (h : a * b = 1) :
    (a * u) * (b * v) = u * v := by
  calc
    (a * u) * (b * v) = (a * b) * (u * v) := by ring
    _ = u * v := by rw [h, one_mul]

/-- The full null boundary is invariant under reciprocal scalings.
Preserving its future orientation additionally requires positive scalings. -/
theorem null_boundary_invariant (a b u v : ℝ) (h : a * b = 1) :
    (a * u) * (b * v) = 0 ↔ u * v = 0 := by
  rw [null_scaling_invariant a b u v h]

/-- Boosts preserve the interval in units with c=1. -/
theorem boost_interval (g b t x : ℝ) (h : g ^ 2 * (1 - b ^ 2) = 1) :
    (g * (t - b * x)) ^ 2 - (g * (x - b * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  calc
    _ = (g ^ 2 * (1 - b ^ 2)) * (t ^ 2 - x ^ 2) := by ring
    _ = t ^ 2 - x ^ 2 := by rw [h, one_mul]

/-- For a right-moving null ray, transformed distance equals c times transformed
time. c is a positive unit conversion; no assertion about a measured number. -/
theorem invariant_speed (c v g dt dx : ℝ) (hc : c ≠ 0)
    (h : dx = c * dt) :
    g * (dx - v * dt) = c * (g * (dt - v * dx / c ^ 2)) := by
  rw [h]
  field_simp [hc]
  <;> ring

/-- The opposite null ray also retains its speed. -/
theorem invariant_speed_left (c v g dt dx : ℝ) (hc : c ≠ 0)
    (h : dx = -c * dt) :
    g * (dx - v * dt) = -c * (g * (dt - v * dx / c ^ 2)) := by
  rw [h]
  field_simp [hc]
  <;> ring

/-- Elementary comparison of nonnegative square roots. -/
private theorem le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra! hn
  have hp : 0 < x + y := by linarith
  have hprod := mul_pos (sub_pos.mpr hn) hp
  nlinarith

/-- Reverse triangle inequality of proper interval in 1+1 dimensions. -/
theorem proper_interval_superadditive (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a * b) + Real.sqrt (c * d) ≤ Real.sqrt ((a + c) * (b + d)) := by
  let x := Real.sqrt (a * b)
  let y := Real.sqrt (c * d)
  let z := Real.sqrt ((a + c) * (b + d))
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  have hy2 : y ^ 2 = c * d := Real.sq_sqrt (mul_nonneg hc hd)
  have hz2 : z ^ 2 = (a + c) * (b + d) :=
    Real.sq_sqrt (mul_nonneg (add_nonneg ha hc) (add_nonneg hb hd))
  have hcross : 2 * x * y ≤ a * d + b * c := by
    apply le_of_sq_le (add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc))
    calc
      (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = 4 * (a * b) * (c * d) := by rw [hx2, hy2]
      _ ≤ (a * d + b * c) ^ 2 := by nlinarith [sq_nonneg (a * d - b * c)]
  change x + y ≤ z
  apply le_of_sq_le hz
  nlinarith [hx2, hy2, hz2, hcross]

/-- Negative-mass-scaled proper time reverses the interval inequality: the
straight free timelike path minimizes this action in the two-segment model. -/
theorem two_segment_action_minimal (a b c d k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hk : 0 ≤ k) :
    -k * Real.sqrt ((a + c) * (b + d)) ≤
      -k * (Real.sqrt (a * b) + Real.sqrt (c * d)) := by
  have h := proper_interval_superadditive a b c d ha hb hc hd
  calc
    _ = -(k * Real.sqrt ((a + c) * (b + d))) := by ring
    _ ≤ -(k * (Real.sqrt (a * b) + Real.sqrt (c * d))) :=
      neg_le_neg (mul_le_mul_of_nonneg_left h hk)
    _ = _ := by ring

end TongWorld
