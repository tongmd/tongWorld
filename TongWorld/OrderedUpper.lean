import TongWorld.OrderedSaddle
import TongWorld.HarmonicPartition
import TongWorld.HaarLaplace

/-! # A polynomial upper prefactor for the circle partition at every coupling -/

noncomputable section
namespace TongWorld

open MeasureTheory Set Filter
open private cramerRate_at_besselRatio from TongWorld.ConfigurationSpaceCrystallization

/-- Reserve one copy of the Laplace integrand for integration. Every other
copy is bounded by its value at the stationary point. -/
theorem ordered_haar_mgf {n j : ℕ} (hn : 0 < n) (hj : 0 < j) {a h : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hs : h = 2 * a * besselRatio h) (h0 : h = 0 → a ≤ 1) :
    (∫ θ : Fin n → ℝ, Real.exp (a * n * harmonicPower j θ) ∂circleProduct n) ≤
      n * Real.exp a * Real.exp (n * (Real.log (besselI0 h) - a * besselRatio h ^ 2)) := by
  let L := Real.log (besselI0 h) - a * besselRatio h ^ 2
  let F (u : ℝ) := Real.exp (-u) * besselI0 (2 * Real.sqrt (a * u))
  have hL : 0 ≤ L := by
    simpa [L, besselI0_zero] using ordered_saddle_max ha hh hs h0 (u := 0) le_rfl
  have hn' : (0 : ℝ) < n := by positivity
  have hF : (∫ t in Ioi (0 : ℝ), F ((n : ℝ)⁻¹ * t)) = n * Real.exp a := by
    rw [integral_comp_mul_left_Ioi F 0 (inv_pos.mpr hn'), mul_zero, inv_inv, smul_eq_mul]
    exact congrArg ((n : ℝ) * ·) (bessel_laplace ha)
  have hi : IntegrableOn (fun t => F ((n : ℝ)⁻¹ * t)) (Ioi (0 : ℝ)) :=
    Integrable.of_integral_ne_zero (by rw [hF]; positivity)
  unfold harmonicPower
  rw [haar_laplace hn hj ha, ← hF, ← integral_mul_const]
  refine integral_mono_ae (haar_laplace_integrable hn ha) (hi.mul_const _) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  let u := (n : ℝ)⁻¹ * t
  have hu : 0 ≤ u := mul_nonneg (inv_nonneg.mpr hn'.le) (le_of_lt ht)
  let B := besselI0 (2 * Real.sqrt (a * u))
  have hB : 0 < B := zero_lt_one.trans_le (besselI0_ge_one _)
  have hsad : Real.log B - u ≤ L := ordered_saddle_max ha hh hs h0 hu
  have heq : a * t / n = a * u := by unfold u; ring
  have hnu : (n : ℝ) * u = t := mul_inv_cancel_left₀ hn'.ne' t
  rw [heq]
  change Real.exp (-t) * B ^ n ≤ Real.exp (-u) * B * Real.exp (n * L)
  conv => lhs; rhs; rw [← Real.exp_log hB, ← Real.exp_nat_mul]
  conv => rhs; lhs; rhs; rw [← Real.exp_log hB]
  simp only [← Real.exp_add, Real.exp_le_exp]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hnu, hL, mul_le_mul_of_nonneg_left hsad (sub_nonneg.mpr hn1)]

private theorem ordered_weight_bound {n : ℕ} {γ b x : ℝ} (hγ : 0 ≤ γ) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (m : ℝ) :
    (1 + b * x) ^ ⌊γ * n⌋₊ ≤
      Real.exp (n * (γ * Real.log (1 + b * m ^ 2) - γ * b / (1 + b * m ^ 2) * m ^ 2)) *
      Real.exp (γ * b / (1 + b * m ^ 2) * n * x) := by
  have h1 : 0 < 1 + b * x := by positivity
  have h2 : 0 < 1 + b * m ^ 2 := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at ht
  have hlog : 0 ≤ Real.log (1 + b * x) :=
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hb hx))
  rw [← Real.exp_add]
  conv => lhs; rw [← Real.exp_log h1, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ γ * (n : ℝ))) hlog).trans ?_
  have he : Real.log (1 + b * x) ≤ Real.log (1 + b * m ^ 2) +
      ((1 + b * x) / (1 + b * m ^ 2) - 1) := by linarith only [ht]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ γ * (n : ℝ))).trans_eq ?_
  field_simp
  ring

theorem circlePartition_ordered_upper {n : ℕ} (hn : 0 < n) {γ b h : ℝ}
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hs : h = 2 * (γ * b / (1 + b * besselRatio h ^ 2)) * besselRatio h)
    (h0 : h = 0 → γ * b ≤ 1) :
    circlePartition n ⌊γ * n⌋₊ b ≤
      n * Real.exp (1 + γ * b) * Real.exp (n * circlePhiAtt γ b (besselRatio h)) := by
  let m := besselRatio h
  let a := γ * b / (1 + b * m ^ 2)
  let C := γ * Real.log (1 + b * m ^ 2) - a * m ^ 2
  let L := Real.log (besselI0 h) - a * m ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ γ * b :=
    div_le_self (mul_nonneg hγ hb) (le_add_of_nonneg_right (by positivity))
  have hphi : circlePhiAtt γ b m = C + L := by
    unfold circlePhiAtt C L
    rw [show cramerRate m = h * m - Real.log (besselI0 h) from cramerRate_at_besselRatio hh]
    have hs' : h = 2 * a * m := hs
    linear_combination -m * hs'
  rw [← harmonicWeight_eq_partition (by decide : 0 < 1)]
  calc
    _ ≤ ∫ θ, Real.exp (n * C) * Real.exp (a * n * harmonicPower 1 θ) ∂circleProduct n := by
      refine integral_mono (harmonicWeight_integrable n 1 _ hb)
        ((haar_mgf_integrable n 1 ha).const_mul _) fun θ => ?_
      exact ordered_weight_bound hγ hb (harmonicPower_mem 1 θ).1 m
    _ ≤ Real.exp (n * C) * (n * Real.exp a * Real.exp (n * L)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (ordered_haar_mgf hn (by decide : 0 < 1)
        ha hh hs (fun he => ha'.trans (h0 he))) (Real.exp_pos _).le
    _ = n * Real.exp a * Real.exp (n * circlePhiAtt γ b m) := by
      rw [hphi, mul_add, Real.exp_add]
      ring
    _ ≤ _ := by
      have ha1 : a ≤ 1 + γ * b := by linarith only [ha']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha1) (Nat.cast_nonneg n)) (Real.exp_pos _).le

end TongWorld
end
