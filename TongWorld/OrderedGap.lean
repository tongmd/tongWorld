import TongWorld.OrderedUpper

/-! # A quantitative gap away from the stationary amplitude -/

namespace TongWorld

open MeasureTheory Set Filter
open private cramerRate_at_besselRatio from TongWorld.ConfigurationSpaceCrystallization
open private circle_weight_integrable from TongWorld.ContinuousLawSelectionLimits

/-- Applying the elementary logarithm bound on each side of the arithmetic
midpoint gives a quadratic remainder uniform for arguments at most two. -/
private theorem log_tangent_gap {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 2)
    (hy : 0 < y) (hy' : y ≤ 2) :
    Real.log x - Real.log y ≤ (x - y) / y - (x - y)^2 / 16 := by
  let z := (x + y) / 2
  have hz : 0 < z := by unfold z; positivity
  have hu := Real.log_le_sub_one_of_pos (div_pos hx hz)
  have hv := Real.log_le_sub_one_of_pos (div_pos hz hy)
  rw [Real.log_div hx.ne' hz.ne'] at hu
  rw [Real.log_div hz.ne' hy.ne'] at hv
  calc
    _ ≤ (x / z - 1) + (z / y - 1) := by linarith only [hu, hv]
    _ = (x - y) / y - (x - y)^2 / (2 * (x + y) * y) := by
      unfold z
      field_simp
      ring
    _ ≤ _ := by
      refine sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_) _
      have h2 : x + y ≤ 4 := by linarith
      nlinarith [mul_le_mul h2 hy' hy.le (by norm_num)]

private theorem ordered_weight_gap {n : ℕ} {γ b x m δ : ℝ} (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hm : m^2 ≤ 1)
    (hδ : 0 ≤ δ) (hgap : δ ≤ |x - m^2|) :
    (1 + b * x) ^ ⌊γ * n⌋₊ ≤
      Real.exp (n * (γ * Real.log (1 + b * m ^ 2) -
        γ * b / (1 + b * m ^ 2) * m ^ 2 - γ * (b * δ)^2 / 16)) *
      Real.exp (γ * b / (1 + b * m ^ 2) * n * x) := by
  have hx0 := hx.1
  have h1 : 0 < 1 + b * x := by positivity
  have h2 : 0 < 1 + b * m ^ 2 := by positivity
  have ht := log_tangent_gap h1
    (by linarith [mul_le_of_le_one_left hx0 hb', hx.2]) h2
    (by linarith [mul_le_of_le_one_left (sq_nonneg m) hb'])
  have hd : (b * δ)^2 ≤ (1 + b * x - (1 + b * m^2))^2 := by
    rw [show 1 + b * x - (1 + b * m^2) = b * (x - m^2) by ring,
      mul_pow, mul_pow, ← sq_abs (x - m^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hgap _) (sq_nonneg _)
  have hlog : 0 ≤ Real.log (1 + b * x) :=
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hb hx0))
  rw [← Real.exp_add]
  conv => lhs; rw [← Real.exp_log h1, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ γ * (n : ℝ))) hlog).trans ?_
  have he : Real.log (1 + b * x) ≤ Real.log (1 + b * m ^ 2) +
      ((1 + b * x - (1 + b * m ^ 2)) / (1 + b * m ^ 2) - (b * δ)^2 / 16) :=
    by linarith only [ht, hd]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ γ * (n : ℝ))).trans_eq ?_
  field_simp
  ring

/-- The unnormalized mass outside a squared-amplitude window has a strict
exponential gap relative to the variational pressure. -/
theorem ordered_tail_mass {n : ℕ} (hn : 0 < n) {γ b h δ : ℝ} (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hh : 0 ≤ h)
    (hs : h = 2 * (γ * b / (1 + b * besselRatio h ^ 2)) * besselRatio h)
    (h0 : h = 0 → γ * b ≤ 1) (hδ : 0 ≤ δ) :
    (∫ θ in {θ : Fin n → ℝ | δ ≤ |orderParamSq θ - besselRatio h ^ 2|},
      (1 + b * orderParamSq θ) ^ ⌊γ * n⌋₊ ∂circleProduct n) ≤
      n * Real.exp (γ * b) * Real.exp (n * circlePhiAtt γ b (besselRatio h)) *
        Real.exp (-(γ * (b * δ)^2 / 16) * n) := by
  let m := besselRatio h
  let a := γ * b / (1 + b * m ^ 2)
  let d := γ * (b * δ)^2 / 16
  let C := γ * Real.log (1 + b * m ^ 2) - a * m ^ 2 - d
  let L := Real.log (besselI0 h) - a * m ^ 2
  let E := {θ : Fin n → ℝ | δ ≤ |orderParamSq θ - m ^ 2|}
  have hm : m ^ 2 ≤ 1 := pow_le_one₀ (besselRatio_strictMono_range.2.1 h hh).1
    (besselRatio_strictMono_range.2.1 h hh).2.le
  have hE : MeasurableSet E := by
    apply measurableSet_le measurable_const
    unfold orderParamSq
    fun_prop
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ γ * b :=
    div_le_self (mul_nonneg hγ hb) (le_add_of_nonneg_right (by positivity))
  have hphi : circlePhiAtt γ b m - d = C + L := by
    unfold circlePhiAtt C L
    rw [show cramerRate m = h * m - Real.log (besselI0 h) from cramerRate_at_besselRatio hh]
    have hs' : h = 2 * a * m := hs
    linear_combination -m * hs'
  have hi : Integrable (fun θ => Real.exp (a * n * orderParamSq θ)) (circleProduct n) := by
    simpa only [Nat.cast_one, one_mul] using haar_mgf_integrable n 1 ha
  have hmgf : (∫ θ, Real.exp (a * n * orderParamSq θ) ∂circleProduct n) ≤
      n * Real.exp a * Real.exp (n * L) := by
    simpa only [harmonicPower, Nat.cast_one, one_mul] using
      ordered_haar_mgf hn (by decide : 0 < 1) ha hh hs (fun he => ha'.trans (h0 he))
  calc
    _ ≤ ∫ θ in E, Real.exp (n * C) * Real.exp (a * n * orderParamSq θ) ∂circleProduct n := by
      refine setIntegral_mono_on (circle_weight_integrable n _ b).integrableOn
        (hi.const_mul _).integrableOn hE fun θ hθ => ?_
      exact ordered_weight_gap hγ hb hb' (orderParamSq_mem_Icc θ) hm hδ hθ
    _ ≤ ∫ θ, Real.exp (n * C) * Real.exp (a * n * orderParamSq θ) ∂circleProduct n :=
      setIntegral_le_integral (hi.const_mul _) (Eventually.of_forall fun _ => by positivity)
    _ ≤ Real.exp (n * C) * (n * Real.exp a * Real.exp (n * L)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ ≤ Real.exp (n * C) * (n * Real.exp (γ * b) * Real.exp (n * L)) := by
      gcongr
    _ = _ := by
      rw [show circlePhiAtt γ b (besselRatio h) = C + L + d from sub_eq_iff_eq_add.mp hphi]
      change _ = _ * Real.exp (-d * n)
      rw [mul_assoc ((n : ℝ) * Real.exp (γ * b)) (Real.exp (n * (C+L+d))) (Real.exp (-d * n)), ← Real.exp_add,
        show (n : ℝ) * (C + L + d) + -d * n = n * C + n * L by ring, Real.exp_add]
      ring

end TongWorld
