import TongWorld.HaarBessel

/-!
# A finite-volume lower bound from the stationary field

On the physical range of the amplitude the log reward lies above its
tangent at the self-consistent amplitude. The average of the exponential
of this tangent is bounded below by the Haar Bessel transform.
-/

namespace TongWorld
open MeasureTheory Filter Set
open private cramerRate_at_besselRatio from TongWorld.ConfigurationSpaceCrystallization
open private circle_weight_integrable from TongWorld.ContinuousLawSelectionLimits

private theorem ordered_tangent {γ b h m x : ℝ} (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : m ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hs : h = 2 * (γ*b / (1+b*m^2)) * m) :
    γ * Real.log (1+b*m^2) - h*m ≤ γ * Real.log (1+b*x^2) - h*x := by
  let f (z : ℝ) := γ * Real.log (1+b*z^2) - h*z
  have hd (z : ℝ) : HasDerivAt f
      (2*γ*b*(z-m)*(1-b*z*m) / ((1+b*z^2)*(1+b*m^2))) z := by
    have hp : 1+b*z^2 ≠ 0 := by positivity
    have hp' : 1+b*m^2 ≠ 0 := by positivity
    have hlog := (((hasDerivAt_pow 2 z).const_mul b).const_add 1).log hp
    convert (hlog.const_mul γ).sub ((hasDerivAt_id z).const_mul h) using 1
    rw [hs]
    norm_num
    field_simp
    ring
  have hsign (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ 1-b*z*m := by
    exact sub_nonneg.mpr ((mul_le_of_le_one_left hm.1
      ((mul_le_of_le_one_left hz.1 hb').trans hz.2)).trans hm.2)
  change f m ≤ f x
  rcases le_total m x with hl | hl
  · apply (monotoneOn_of_deriv_nonneg (convex_Icc m x)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_)
        ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl
    intro z hz
    rw [interior_Icc] at hz
    rw [(hd z).deriv]
    have hp := hsign z ⟨hm.1.trans hz.1.le,hz.2.le.trans hx.2⟩
    have hmz := sub_nonneg.mpr hz.1.le
    positivity
  · apply (antitoneOn_of_deriv_nonpos (convex_Icc x m)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_)
        ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl
    intro z hz
    rw [interior_Icc] at hz
    rw [(hd z).deriv]
    have hp := hsign z ⟨hx.1.trans hz.1.le,hz.2.le.trans hm.2⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (sub_nonpos.mpr hz.2.le)) hp) (by positivity)

theorem besselI0_le_exp_linear {h : ℝ} (hh : 0 ≤ h) : besselI0 h ≤ Real.exp h := by
  rw [besselI0_eq_circle_integral, ← circle_integral_eq_interval]
  calc
    _ ≤ ∫ _ : ℝ, Real.exp h ∂μ_circle :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (integrable_const _) (Eventually.of_forall fun x =>
          Real.exp_le_exp.mpr (mul_le_of_le_one_right hh (Real.cos_le_one x)))
    _ = _ := by simp

private theorem ordered_pointwise {n : ℕ} {γ b h m x : ℝ}
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hh : 0 ≤ h)
    (hm : m ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hs : h = 2 * (γ*b / (1+b*m^2)) * m) :
    Real.exp (n * (γ * Real.log (1+b*m^2) - h*m)) * besselI0 (h*n*x) ≤
      (1+b) * (1+b*x^2)^⌊γ * n⌋₊ := by
  have hx0 := hx.1
  have hx1 : 1+b*x^2 ≤ 1+b :=
    add_le_add le_rfl (mul_le_of_le_one_right hb (pow_le_one₀ hx.1 hx.2))
  have hp : 0 < 1+b*x^2 := by positivity
  have hlog := Real.log_nonneg (show 1 ≤ 1+b*x^2 from le_add_of_nonneg_right (by positivity))
  have hf := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (γ * (n:ℝ))).le hlog
  have ht := mul_le_mul_of_nonneg_left (ordered_tangent hγ hb hb' hm hx hs)
    (Nat.cast_nonneg (α := ℝ) n)
  calc
    _ ≤ Real.exp (n * (γ * Real.log (1+b*m^2) - h*m)) * Real.exp (h*n*x) :=
      mul_le_mul_of_nonneg_left (besselI0_le_exp_linear (by positivity)) (Real.exp_pos _).le
    _ ≤ (1+b*x^2) * (1+b*x^2)^⌊γ*n⌋₊ := by
      rw [← Real.exp_add, ← Real.exp_log hp, ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [ht,hf])
    _ ≤ _ := mul_le_mul_of_nonneg_right hx1 (by positivity)

/-- A stationary nonnegative field supplies a lower bound for every n.
The factor 1+b absorbs the rounding of the number of checks. -/
theorem circlePartition_ordered_lower {n : ℕ} (hn : 0 < n) {γ b h : ℝ}
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hh : 0 ≤ h)
    (hs : h = 2 * (γ * b / (1 + b * besselRatio h ^ 2)) * besselRatio h) :
    Real.exp ((n:ℝ) * circlePhiAtt γ b (besselRatio h)) / (1 + b) ≤
      circlePartition n ⌊γ * n⌋₊ b := by
  let m := besselRatio h
  have hm : m ∈ Icc (0:ℝ) 1 := show 0 ≤ m ∧ m ≤ 1 from
    ⟨(besselRatio_strictMono_range.2.1 h hh).1,(besselRatio_strictMono_range.2.1 h hh).2.le⟩
  let c := Real.exp (n * (γ * Real.log (1+b*m^2) - h*m))
  have hp : 0 < besselI0 h := zero_lt_one.trans_le (besselI0_ge_one h)
  have he : Real.exp (n * circlePhiAtt γ b (besselRatio h)) = c * besselI0 h ^ n := by
    rw [circlePhiAtt, cramerRate_at_besselRatio hh,
      show γ * Real.log (1+b*besselRatio h^2) - (h*besselRatio h - Real.log (besselI0 h)) =
        γ * Real.log (1+b*m^2) - h*m + Real.log (besselI0 h) by unfold m; ring,
      mul_add, Real.exp_add, Real.exp_nat_mul (Real.log (besselI0 h)), Real.exp_log hp]
  have hB : (∫ θ : Fin n → ℝ, besselI0 (h * n * Real.sqrt (orderParamSq θ))
      ∂circleProduct n) = besselI0 h ^ n := by
    simpa only [Nat.cast_one,one_mul] using haar_bessel hn (by decide : 0 < 1) h
  have hI : Integrable (fun θ : Fin n → ℝ => besselI0 (h * n * Real.sqrt (orderParamSq θ)))
      (circleProduct n) := by
    apply Integrable.of_integral_ne_zero
    rw [hB]
    exact pow_ne_zero _ hp.ne'
  rw [div_le_iff₀ (by positivity), he, ← hB, mul_comm (circlePartition _ _ _),
    circlePartition, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hI.const_mul c)
    ((circle_weight_integrable n ⌊γ*n⌋₊ b).const_mul (1+b)) ?_
  intro θ
  have hx : Real.sqrt (orderParamSq θ) ∈ Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (orderParamSq_mem_Icc θ).2⟩
  have hθ := ordered_pointwise (n := n) hγ hb hb' hh hm hx hs
  rwa [Real.sq_sqrt (orderParamSq_mem_Icc θ).1] at hθ

end TongWorld
