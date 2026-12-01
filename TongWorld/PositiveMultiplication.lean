import TongWorld.UnboundedMultiplication

/-! # Actual positive contraction semigroup for a nonnegative measurable energy -/
namespace TongWorld
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexOrder
noncomputable section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (h : X → ℝ) (hh : Measurable h) (hpos : ∀ x, 0 ≤ h x)

def heatCoefficient (t : ℝ) (x : X) : ℂ := (Real.exp (-t*h x) : ℂ)

include hpos in
theorem heatCoefficient_bound (t : ℝ) (ht : 0 ≤ t) (x : X) :
    ‖heatCoefficient h t x‖ ≤ 1 := by
  rw [heatCoefficient,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [hpos x])

def heatAction (t : ℝ) (ht : 0 ≤ t) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (boundedMultiplier_memLp μ (heatCoefficient h t) (by unfold heatCoefficient; fun_prop)
    (heatCoefficient_bound h hpos t ht) f).toLp _

theorem heatAction_ae (t : ℝ) (ht : 0 ≤ t) (f : Lp ℂ 2 μ) :
    heatAction μ h hh hpos t ht f =ᵐ[μ] fun x => heatCoefficient h t x*f x :=
  MemLp.coeFn_toLp _

theorem heatAction_add (t : ℝ) (ht : 0 ≤ t) (f g : Lp ℂ 2 μ) :
    heatAction μ h hh hpos t ht (f+g) =
      heatAction μ h hh hpos t ht f+heatAction μ h hh hpos t ht g := by
  apply Lp.ext
  filter_upwards [heatAction_ae μ h hh hpos t ht (f+g),heatAction_ae μ h hh hpos t ht f,
    heatAction_ae μ h hh hpos t ht g,Lp.coeFn_add f g,
    Lp.coeFn_add (heatAction μ h hh hpos t ht f) (heatAction μ h hh hpos t ht g)]
      with x hfg hf hg ha hb
  rw [hfg,hb]
  simp only [Pi.add_apply]
  rw [hf,hg,ha]
  simp only [Pi.add_apply,mul_add]

theorem heatAction_smul (t : ℝ) (ht : 0 ≤ t) (c : ℂ) (f : Lp ℂ 2 μ) :
    heatAction μ h hh hpos t ht (c • f) = c • heatAction μ h hh hpos t ht f := by
  apply Lp.ext
  filter_upwards [heatAction_ae μ h hh hpos t ht (c • f),
    heatAction_ae μ h hh hpos t ht f,Lp.coeFn_smul c f,
    Lp.coeFn_smul c (heatAction μ h hh hpos t ht f)] with x hcf hf ha hb
  rw [hcf,hb]
  simp only [Pi.smul_apply]
  rw [hf,ha]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem heatAction_contraction (t : ℝ) (ht : 0 ≤ t) (f : Lp ℂ 2 μ) :
    ‖heatAction μ h hh hpos t ht f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
  apply eLpNorm_mono_ae
  filter_upwards [heatAction_ae μ h hh hpos t ht f] with x hx
  rw [hx,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (heatCoefficient_bound h hpos t ht x)

def heatOperator (t : ℝ) (ht : 0 ≤ t) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := heatAction μ h hh hpos t ht
      map_add' := heatAction_add μ h hh hpos t ht
      map_smul' := heatAction_smul μ h hh hpos t ht } 1
    (fun f => by simpa using heatAction_contraction μ h hh hpos t ht f)

theorem heatOperator_semigroup (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heatOperator μ h hh hpos (s+t) (add_nonneg hs ht) =
      heatOperator μ h hh hpos s hs * heatOperator μ h hh hpos t ht := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [heatAction_ae μ h hh hpos (s+t) (add_nonneg hs ht) f,
    heatAction_ae μ h hh hpos s hs (heatAction μ h hh hpos t ht f),
    heatAction_ae μ h hh hpos t ht f] with x hst hxs hxt
  change heatAction μ h hh hpos (s+t) (add_nonneg hs ht) f x =
    heatAction μ h hh hpos s hs (heatAction μ h hh hpos t ht f) x
  rw [hst,hxs,hxt]
  have he : heatCoefficient h (s+t) x = heatCoefficient h s x*heatCoefficient h t x := by
    simp only [heatCoefficient,neg_add,add_mul,Real.exp_add,Complex.ofReal_mul]
  rw [he,mul_assoc]

theorem heatOperator_zero : heatOperator μ h hh hpos 0 le_rfl = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [heatAction_ae μ h hh hpos 0 le_rfl f] with x hx
  simpa [heatCoefficient,heatOperator,heatAction] using hx

theorem heatOperator_positive (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ heatOperator μ h hh hpos t ht := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  constructor
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [heatAction_ae μ h hh hpos t ht f,
      heatAction_ae μ h hh hpos t ht g] with x hf hg
    change inner (heatAction μ h hh hpos t ht f x) (g x) =
      inner (f x) (heatAction μ h hh hpos t ht g x)
    rw [hf,hg]
    simp only [RCLike.inner_apply,heatCoefficient,map_mul,Complex.conj_ofReal]
    ring
  · intro f
    change (⟪heatOperator μ h hh hpos t ht f,f⟫_ℂ).re ≥ 0
    rw [L2.inner_def]
    have hr : (∫ x, ⟪(heatOperator μ h hh hpos t ht f) x,f x⟫_ℂ ∂μ).re =
        ∫ x, (⟪(heatOperator μ h hh hpos t ht f) x,f x⟫_ℂ).re ∂μ :=
      (integral_re (L2.integrable_inner (𝕜 := ℂ) (heatOperator μ h hh hpos t ht f) f)).symm
    rw [hr]
    apply integral_nonneg_of_ae
    filter_upwards [heatAction_ae μ h hh hpos t ht f] with x hx
    change 0 ≤ (inner (heatAction μ h hh hpos t ht f x) (f x) : ℂ).re
    rw [hx]
    simp only [RCLike.inner_apply,heatCoefficient,map_mul,Complex.conj_ofReal]
    have he : f x * ((Real.exp (-t*h x) : ℂ) * star (f x)) =
        (Real.exp (-t*h x) : ℂ)*(star (f x)*f x) := by ring
    change 0 ≤ (f x * ((Real.exp (-t*h x) : ℂ)*star (f x))).re
    have hn : star (f x)*f x = (Complex.normSq (f x) : ℂ) :=
      Complex.normSq_eq_conj_mul_self.symm
    rw [he,hn]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)

end
end TongWorld
