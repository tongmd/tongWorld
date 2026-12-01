import Mathlib

/-! # Actual radial derivatives of the higher-dimensional central-force model -/
namespace TongWorld
open Set Filter

noncomputable def radialPotential (m k L d r : ℝ) : ℝ :=
  L^2 / (2*m) * r ^ (-2 : ℝ) - k * r ^ (2-d)

noncomputable def radialForceDerivative (m k L d r : ℝ) : ℝ :=
  -(L^2/m) * r ^ (-3 : ℝ) + k*(d-2) * r ^ (1-d)

/-- Differentiation of the actual effective potential on positive radii. -/
theorem radialPotential_hasDerivAt (m k L d r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialPotential m k L d)
      (radialForceDerivative m k L d r) r := by
  have h₁ := (Real.hasDerivAt_rpow_const (x := r) (p := -2) (Or.inl hr.ne')).const_mul (L^2/(2*m))
  have h₂ := (Real.hasDerivAt_rpow_const (x := r) (p := 2-d) (Or.inl hr.ne')).const_mul k
  convert h₁.sub h₂ using 1
  dsimp [radialForceDerivative]
  rw [show (-2 : ℝ)-1 = -3 by ring, show 2-d-1 = 1-d by ring]
  ring

/-- The true second derivative, before imposing a circular-orbit equation. -/
theorem radialForceDerivative_hasDerivAt (m k L d r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialForceDerivative m k L d)
      (3*(L^2/m)*r^(-4 : ℝ) - k*(d-2)*(d-1)*r^(-d)) r := by
  have h₁ := (Real.hasDerivAt_rpow_const (x := r) (p := -3) (Or.inl hr.ne')).const_mul (-(L^2/m))
  have h₂ := (Real.hasDerivAt_rpow_const (x := r) (p := 1-d) (Or.inl hr.ne')).const_mul (k*(d-2))
  convert h₁.add h₂ using 1
  rw [show (-3 : ℝ)-1 = -4 by ring, show 1-d-1 = -d by ring]
  ring

/-- The iterated derivative of the potential itself, not a separately
postulated force function. The local equality uses a positive-radius neighborhood. -/
theorem radialPotential_second_hasDerivAt (m k L d r : ℝ) (hr : 0 < r) :
    HasDerivAt (deriv (radialPotential m k L d))
      (3*(L^2/m)*r^(-4 : ℝ) - k*(d-2)*(d-1)*r^(-d)) r := by
  apply (radialForceDerivative_hasDerivAt m k L d r hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (radialPotential_hasDerivAt m k L d s hs).deriv

/-- At a genuine stationary radius, the second derivative has the dimension
factor `(d−2)(4−d)`. Stationarity is expressed using the actual `deriv`. -/
theorem stationary_orbit_curvature (m k L d r : ℝ) (hr : 0 < r)
    (hstat : deriv (radialPotential m k L d) r = 0) :
    deriv (deriv (radialPotential m k L d)) r = k*(d-2)*(4-d)*r^(-d) := by
  rw [(radialPotential_hasDerivAt m k L d r hr).deriv] at hstat
  rw [(radialPotential_second_hasDerivAt m k L d r hr).deriv]
  have he := congrArg (fun z : ℝ => z * r^(-1 : ℝ)) hstat
  dsimp [radialForceDerivative] at he
  have h₁ : r^(-3 : ℝ) * r^(-1 : ℝ) = r^(-4 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have h₂ : r^(1-d) * r^(-1 : ℝ) = r^(-d) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  simp only [add_mul, mul_assoc, zero_mul] at he
  rw [h₁, h₂] at he
  nlinarith

/-- Strict radial curvature is possible exactly below dimension four, within
the stated d>2 attractive-force regime. This is a calculus result, not an
assumption that observers require radial stability. -/
theorem stationary_orbit_curvature_positive_iff (m k L d r : ℝ)
    (hk : 0 < k) (hd : 2 < d) (hr : 0 < r)
    (hstat : deriv (radialPotential m k L d) r = 0) :
    0 < deriv (deriv (radialPotential m k L d)) r ↔ d < 4 := by
  rw [stationary_orbit_curvature m k L d r hr hstat]
  have hp : 0 < k*(d-2)*r^(-d) :=
    mul_pos (mul_pos hk (sub_pos.mpr hd)) (Real.rpow_pos_of_pos hr _)
  have he : k*(d-2)*(4-d)*r^(-d) = (k*(d-2)*r^(-d))*(4-d) := by ring
  rw [he, mul_pos_iff_of_pos_left hp]
  exact sub_pos

/-- In dimension four the circular-orbit equation cancels the entire radial
potential on every positive radius; zero second derivative is truly marginal. -/
theorem dimension_four_stationary_potential_zero (m k L r : ℝ) (hr : 0 < r)
    (hstat : deriv (radialPotential m k L 4) r = 0) :
    ∀ s : ℝ, 0 < s → radialPotential m k L 4 s = 0 := by
  rw [(radialPotential_hasDerivAt m k L 4 r hr).deriv] at hstat
  have hc : L^2/m = 2*k := by
    have hp := (Real.rpow_pos_of_pos hr (-3 : ℝ)).ne'
    dsimp [radialForceDerivative] at hstat
    norm_num at hstat
    have he : (-(L^2/m)+2*k)*r^(-3 : ℝ) = 0 := by nlinarith [hstat]
    exact (mul_eq_zero.mp he).resolve_right hp |>.symm |> fun h => by linarith
  intro s hs
  dsimp [radialPotential]
  norm_num
  have he : L^2/(2*m) = k := by rw [mul_comm 2 m, div_mul_eq_div_div, hc]; ring
  rw [he]
  ring

/-- In the physical integer dimension three, a stationary positive-radius
orbit is a strict global minimum over all positive radii. This strengthens
the positive-curvature test to an actual inequality for the full potential. -/
theorem dimension_three_stationary_strict_minimum (m k L r : ℝ)
    (hk : 0 < k) (hr : 0 < r)
    (hstat : deriv (radialPotential m k L 3) r = 0) :
    ∀ s : ℝ, 0 < s → s ≠ r →
      radialPotential m k L 3 r < radialPotential m k L 3 s := by
  rw [(radialPotential_hasDerivAt m k L 3 r hr).deriv] at hstat
  have hc : L^2/m = k*r := by
    dsimp [radialForceDerivative] at hstat
    norm_num at hstat
    have hpow : r^(-2 : ℝ) = r*r^(-3 : ℝ) := by
      calc
        r^(-2 : ℝ) = r^((1 : ℝ)+(-3)) := by norm_num
        _ = r^(1 : ℝ)*r^(-3 : ℝ) := Real.rpow_add hr _ _
        _ = _ := by rw [Real.rpow_one]
    rw [hpow] at hstat
    have he : (L^2/m-k*r)*r^(-3 : ℝ) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (Real.rpow_pos_of_pos hr _).ne')
  intro s hs hsr
  have he : radialPotential m k L 3 s - radialPotential m k L 3 r =
      k*(s-r)^2/(2*r*s^2) := by
    dsimp [radialPotential]
    norm_num
    rw [Real.rpow_neg hs.le, Real.rpow_neg hr.le, Real.rpow_two,
      Real.rpow_two, Real.rpow_neg_one, Real.rpow_neg_one]
    have ha : L^2/(2*m) = k*r/2 := by
      rw [mul_comm 2 m, div_mul_eq_div_div, hc]
    rw [ha]
    field_simp [hr.ne',hs.ne']
    ring
  have hp : 0 < k*(s-r)^2/(2*r*s^2) :=
    div_pos (mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hsr))) (by positivity)
  linarith

end TongWorld
