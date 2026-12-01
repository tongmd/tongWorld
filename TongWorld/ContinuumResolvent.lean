import TongWorld.GreenFunction
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! # The actual continuum heat resolvent
The normalized Gaussian kernel is integrated over positive heat times.
Joint integrability supplies the almost-everywhere Green representative,
its actual Fourier multiplier, and both inverse identities on Schwartz sources.
The time integral converges at nonzero spatial separation. At exceptional
points such as the origin, the Bochner definition selects a representative;
pointwise time-integral convergence there is not assumed.
-/

namespace TongWorld
open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def euclideanHeatKernel (D s : ℝ) (x : V) : ℝ :=
  (4*Real.pi*D*s)^(-(Module.finrank ℝ V : ℝ)/2)*Real.exp (-‖x‖^2/(4*D*s))

private theorem real_gaussian_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : V => Real.exp (-b*‖x‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := V) (b := (b : ℂ)) (by simpa using hb) 0 (0 : V)).re
  simpa only [zero_mul,add_zero,← Complex.ofReal_neg,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.ofReal_re] using h

private theorem heatKernel_gaussian (D s : ℝ) (hD : 0 < D) (hs : 0 < s) :
    euclideanHeatKernel D s = fun x : V =>
      (Real.pi / (4*D*s)⁻¹)^(-(Module.finrank ℝ V : ℝ)/2)*
        Real.exp (-(4*D*s)⁻¹*‖x‖^2) := by
  ext x
  unfold euclideanHeatKernel
  rw [div_inv_eq_mul]
  congr 2 <;> ring

 theorem euclideanHeatKernel_integrable (D s : ℝ) (hD : 0 < D) (hs : 0 < s) :
    Integrable (euclideanHeatKernel D s : V → ℝ) := by
  rw [heatKernel_gaussian D s hD hs]
  exact (real_gaussian_integrable _ (by positivity)).const_mul _

 theorem euclideanHeatKernel_nonneg (D s : ℝ) (hD : 0 < D) (hs : 0 < s) (x : V) :
    0 ≤ euclideanHeatKernel D s x := by
  unfold euclideanHeatKernel
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

 theorem euclideanHeatKernel_mass (D s : ℝ) (hD : 0 < D) (hs : 0 < s) :
    ∫ x : V, euclideanHeatKernel D s x = 1 := by
  rw [heatKernel_gaussian D s hD hs,integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    ← Real.rpow_add (by positivity)]
  have h : (-(Module.finrank ℝ V : ℝ)/2)+(Module.finrank ℝ V : ℝ)/2 = 0 := by ring
  rw [h,Real.rpow_zero]

 theorem euclideanHeatKernel_fourier (D s : ℝ) (hD : 0 < D) (hs : 0 < s) (w : V) :
    𝓕 (fun x : V => (euclideanHeatKernel D s x : ℂ)) w =
      Complex.exp ((-4*Real.pi^2*D*s*‖w‖^2 : ℝ) : ℂ) := by
  let b := (4*D*s)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hgauss := fourierIntegral_gaussian_innerProductSpace
    (V := V) (b := (b : ℂ)) (by simpa using hb) w
  have he : (fun x : V => (euclideanHeatKernel D s x : ℂ)) =
      (((Real.pi/b)^(-(Module.finrank ℝ V : ℝ)/2) : ℝ) : ℂ) •
        (fun x : V => Complex.exp (-(b : ℂ)*‖x‖^2)) := by
    rw [heatKernel_gaussian D s hD hs]
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_neg,Complex.ofReal_pow]
    rfl
  rw [he]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ V) _ w = _
  rw [VectorFourier.fourierIntegral_const_smul]
  change _ * (𝓕 (fun x : V => Complex.exp (-(b : ℂ)*‖x‖^2)) w) = _
  rw [hgauss]
  have hp : (Real.pi/(b : ℂ)) ^ ((Module.finrank ℝ V : ℂ)/2) =
      (((Real.pi/b)^((Module.finrank ℝ V : ℝ)/2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div,Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hp,← mul_assoc,← Complex.ofReal_mul,
    ← Real.rpow_add (div_pos Real.pi_pos hb)]
  have hz : (-(Module.finrank ℝ V : ℝ)/2)+(Module.finrank ℝ V : ℝ)/2 = 0 := by ring
  rw [hz,Real.rpow_zero,Complex.ofReal_one,one_mul]
  congr 1
  dsimp [b]
  push_cast
  field_simp
  ring


/-- The Bochner-selected Green representative. Its almost-everywhere
integrability and its equality with the existing radial kernel are proved below. -/
def euclideanKilledGreen (D mu : ℝ) (x : V) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-mu*s)*euclideanHeatKernel D s x

 theorem euclideanKilledGreen_eq_radial (D mu : ℝ) (x : V) :
    euclideanKilledGreen D mu x =
      killedHeatGreen (Module.finrank ℝ V) D mu ‖x‖ := by
  unfold euclideanKilledGreen killedHeatGreen euclideanHeatKernel
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [sub_eq_add_neg,Real.exp_add]
  have h : -mu*s = -(mu*s) := by ring
  rw [h]
  ring

 theorem killedHeat_joint_integrable (D mu : ℝ) (hD : 0 < D) (hmu : 0 < mu) :
    Integrable (fun p : ℝ × V => Real.exp (-mu*p.1)*euclideanHeatKernel D p.1 p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (fun p : ℝ × V => Real.exp (-mu*p.1)*euclideanHeatKernel D p.1 p.2) := by
    unfold euclideanHeatKernel
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (euclideanHeatKernel_integrable D s hD hs).const_mul _
  · have hi := integrableOn_exp_mul_Ioi (by linarith : -mu < 0) 0
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (euclideanHeatKernel_nonneg D s hD hs _)),integral_const_mul,
      euclideanHeatKernel_mass D s hD hs,mul_one]

 theorem euclideanKilledGreen_integrable (D mu : ℝ) (hD : 0 < D) (hmu : 0 < mu) :
    Integrable (euclideanKilledGreen D mu : V → ℝ) :=
  (killedHeat_joint_integrable D mu hD hmu).integral_prod_right

 theorem euclideanKilledGreen_fourier (D mu : ℝ) (hD : 0 < D) (hmu : 0 < mu) (w : V) :
    𝓕 (fun x : V => (euclideanKilledGreen D mu x : ℂ)) w =
      (((mu+4*Real.pi^2*D*‖w‖^2)⁻¹ : ℝ) : ℂ) := by
  let F : ℝ × V → ℝ := fun p => Real.exp (-mu*p.1)*euclideanHeatKernel D p.1 p.2
  have hi : Integrable F ((volume.restrict (Ioi 0)).prod volume) :=
    killedHeat_joint_integrable D mu hD hmu
  have hci : Integrable (fun p => (F p : ℂ)) ((volume.restrict (Ioi 0)).prod volume) := hi.ofReal
  have hc : Continuous (fun p : ℝ × V => Real.fourierChar (-⟪p.2,w⟫)) := Real.continuous_fourierChar.comp (by fun_prop)
  have hp : Integrable (fun p : ℝ × V => Real.fourierChar (-⟪p.2,w⟫) • (F p : ℂ))
      ((volume.restrict (Ioi 0)).prod volume) := by
    apply hci.norm.mono' (hc.aestronglyMeasurable.smul hci.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun p => le_of_eq (Circle.norm_smul _ _))
  rw [Real.fourierIntegral_eq]
  calc
    _ = ∫ x : V, ∫ s in Ioi (0 : ℝ), Real.fourierChar (-⟪x,w⟫) • (F (s,x) : ℂ) := by
      simp only [F,euclideanKilledGreen,Circle.smul_def,smul_eq_mul,
        integral_const_mul,integral_complex_ofReal]
    _ = ∫ s in Ioi (0 : ℝ), ∫ x : V, Real.fourierChar (-⟪x,w⟫) • (F (s,x) : ℂ) :=
      (integral_integral_swap hp).symm
    _ = ∫ s in Ioi (0 : ℝ), (Real.exp (-mu*s) : ℂ)*
        𝓕 (fun x : V => (euclideanHeatKernel D s x : ℂ)) w := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      dsimp only
      rw [Real.fourierIntegral_eq,← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        dsimp [F]
        simp only [Complex.ofReal_mul,Circle.smul_def,smul_eq_mul]
        ring)
    _ = ∫ s in Ioi (0 : ℝ), Complex.exp
        ((-(mu+4*Real.pi^2*D*‖w‖^2) : ℝ) * (s : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [euclideanHeatKernel_fourier D s hD hs,Complex.ofReal_exp,← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by
      have hh : 0 < mu+4*Real.pi^2*D*‖w‖^2 := by positivity
      have hh' : (-((mu+4*Real.pi^2*D*‖w‖^2 : ℝ) : ℂ)).re < 0 := by
        simpa only [Complex.neg_re,Complex.ofReal_re] using neg_neg_of_pos hh
      simpa only [Complex.ofReal_neg,Complex.ofReal_zero,mul_zero,Complex.exp_zero,div_neg,neg_div,
        neg_neg,one_div,Complex.ofReal_inv] using integral_exp_mul_complex_Ioi hh' 0


def complexConvolution (f g : V → ℂ) (x : V) : ℂ :=
  ∫ y, f y*g (x-y)

 theorem complexConvolution_integrable (f g : V → ℂ) (hf : Integrable f) (hg : Integrable g) :
    Integrable (complexConvolution f g) :=
  hf.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hg

 theorem complexConvolution_fourier (f g : V → ℂ) (hf : Integrable f) (hg : Integrable g) (w : V) :
    𝓕 (complexConvolution f g) w = 𝓕 f w * 𝓕 g w := by
  let fw : V → ℂ := fun x => Real.fourierChar (-⟪x,w⟫) • f x
  let gw : V → ℂ := fun x => Real.fourierChar (-⟪x,w⟫) • g x
  have hfw : Integrable fw := (Real.fourierIntegral_convergent_iff w).mpr hf
  have hgw : Integrable gw := (Real.fourierIntegral_convergent_iff w).mpr hg
  have he (x : V) : Real.fourierChar (-⟪x,w⟫) • complexConvolution f g x =
      complexConvolution fw gw x := by
    unfold complexConvolution
    simp only [Circle.smul_def,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [fw,gw]
    simp only [Circle.smul_def,smul_eq_mul]
    have hc : (Real.fourierChar (-⟪x,w⟫) : ℂ) =
        (Real.fourierChar (-⟪y,w⟫) : ℂ)*(Real.fourierChar (-⟪x-y,w⟫) : ℂ) := by
      rw [← Circle.coe_mul,← Real.fourierChar.map_add_eq_mul]
      congr 2
      rw [inner_sub_left]
      ring
    rw [hc]
    ring
  rw [Real.fourierIntegral_eq]
  simp_rw [he]
  exact integral_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hfw hgw

/-- The actual heat-integral kernel acts by the reciprocal elliptic symbol
under Fourier transformation, for every integrable source. -/
 theorem killedGreen_convolution_fourier (D mu : ℝ) (hD : 0 < D) (hmu : 0 < mu)
    (f : V → ℂ) (hf : Integrable f) (w : V) :
    𝓕 (complexConvolution (fun x : V => (euclideanKilledGreen D mu x : ℂ)) f) w =
      𝓕 f w / ((mu+4*Real.pi^2*D*‖w‖^2 : ℝ) : ℂ) := by
  calc
    _ = 𝓕 (fun x : V => (euclideanKilledGreen D mu x : ℂ)) w * 𝓕 f w :=
      complexConvolution_fourier _ f (euclideanKilledGreen_integrable D mu hD hmu).ofReal hf w
    _ = _ := by
      rw [euclideanKilledGreen_fourier D mu hD hmu,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]


 theorem schwartz_directional_fourier (f : SchwartzMap V ℂ) (v w : V) :
    𝓕 (SchwartzMap.pderivCLM ℂ v f) w =
      (2*Real.pi*Complex.I)*(⟪v,w⟫ : ℂ)*𝓕 f w := by
  have h := congrArg (fun h : V → (V →L[ℝ] ℂ) => h w v)
    (Real.fourierIntegral_fderiv f.integrable f.differentiable
      (SchwartzMap.fderivCLM ℂ f).integrable)
  dsimp only at h
  have hfd : Integrable (fderiv ℝ (f : V → ℂ)) := (SchwartzMap.fderivCLM ℂ f).integrable
  rw [Real.fourierIntegral_continuousLinearMap_apply hfd] at h
  change 𝓕 (fun x => fderiv ℝ (f : V → ℂ) x v) w = _
  rw [h]
  simp only [VectorFourier.fourierSMulRight_apply,ContinuousLinearMap.neg_apply,
    innerSL_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_neg,real_inner_comm w v]
  ring

private theorem schwartz_sum_apply {κ : Type*} (s : Finset κ)
    (f : κ → SchwartzMap V ℂ) (x : V) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  have h := congrArg (fun g : V → ℂ => g x) (map_sum (SchwartzMap.coeHom V ℂ) f s)
  simpa only [SchwartzMap.coe_coeHom,Finset.sum_apply] using h

variable {ι : Type*} [Fintype ι]

def schwartzLaplacian (b : OrthonormalBasis ι ℝ V) (f : SchwartzMap V ℂ) : SchwartzMap V ℂ :=
  ∑ i, SchwartzMap.pderivCLM ℂ (b i) (SchwartzMap.pderivCLM ℂ (b i) f)

 theorem schwartzLaplacian_apply (b : OrthonormalBasis ι ℝ V) (f : SchwartzMap V ℂ) (x : V) :
    schwartzLaplacian b f x =
      ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b i) := by
  unfold schwartzLaplacian
  rw [schwartz_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

 theorem schwartzLaplacian_fourier (b : OrthonormalBasis ι ℝ V) (f : SchwartzMap V ℂ) (w : V) :
    𝓕 (schwartzLaplacian b f) w =
      (-4*Real.pi^2*‖w‖^2 : ℂ)*𝓕 f w := by
  change (SchwartzMap.fourierTransformCLM ℂ (schwartzLaplacian b f)) w = _
  simp only [schwartzLaplacian,map_sum,schwartz_sum_apply,SchwartzMap.fourierTransformCLM_apply]
  simp_rw [schwartz_directional_fourier]
  have hi : (∑ i, (⟪b i,w⟫ : ℂ)^2) = (‖w‖ : ℂ)^2 := by
    have hh := b.sum_sq_norm_inner w
    simp only [Real.norm_eq_abs,sq_abs] at hh
    exact_mod_cast hh
  calc
    _ = (-4*(Real.pi : ℂ)^2)*(∑ i, (⟪b i,w⟫ : ℂ)^2)*𝓕 f w := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring_nf
      simp [Complex.I_sq]
    _ = _ := by rw [hi]

def schwartzElliptic (b : OrthonormalBasis ι ℝ V) (D mu : ℝ)
    (f : SchwartzMap V ℂ) : SchwartzMap V ℂ :=
  (mu : ℂ) • f - (D : ℂ) • schwartzLaplacian b f

 theorem schwartzElliptic_apply (b : OrthonormalBasis ι ℝ V) (D mu : ℝ)
    (f : SchwartzMap V ℂ) (x : V) :
    schwartzElliptic b D mu f x = (mu : ℂ)*f x-
      (D : ℂ)*(∑ i, fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b i)) := by
  simp [schwartzElliptic,schwartzLaplacian_apply]

 theorem schwartzElliptic_fourier (b : OrthonormalBasis ι ℝ V) (D mu : ℝ)
    (f : SchwartzMap V ℂ) (w : V) :
    𝓕 (schwartzElliptic b D mu f) w =
      ((mu+4*Real.pi^2*D*‖w‖^2 : ℝ) : ℂ)*𝓕 f w := by
  change (SchwartzMap.fourierTransformCLM ℂ (schwartzElliptic b D mu f)) w = _
  simp only [schwartzElliptic,map_sub,map_smul,SchwartzMap.sub_apply,SchwartzMap.smul_apply,
    SchwartzMap.fourierTransformCLM_apply,smul_eq_mul,schwartzLaplacian_fourier]
  push_cast
  ring


/-- Convolution with the actual killed heat integral is a left
inverse of the actual constant-coefficient elliptic differential operator
on every Schwartz test function. -/
 theorem killedGreen_schwartz_resolvent (b : OrthonormalBasis ι ℝ V)
    (D mu : ℝ) (hD : 0 < D) (hmu : 0 < mu) (f : SchwartzMap V ℂ) :
    complexConvolution (fun x : V => (euclideanKilledGreen D mu x : ℂ))
      (schwartzElliptic b D mu f) = f := by
  let g : V → ℂ := fun x => (euclideanKilledGreen D mu x : ℂ)
  let h := schwartzElliptic b D mu f
  have hg : Integrable g := (euclideanKilledGreen_integrable D mu hD hmu).ofReal
  have hi : Integrable (complexConvolution g h) := complexConvolution_integrable g h hg h.integrable
  have hb : BddAbove (Set.range fun x => ‖h x‖) := by
    refine ⟨SchwartzMap.seminorm ℝ 0 0 h,?_⟩
    rintro _ ⟨x,rfl⟩
    exact SchwartzMap.norm_le_seminorm ℝ h x
  have hc : Continuous (complexConvolution g h) :=
    hb.continuous_convolution_right_of_integrable (L := ContinuousLinearMap.mul ℂ ℂ) hg h.continuous
  have he : 𝓕 (complexConvolution g h) = 𝓕 f := by
    ext w
    rw [killedGreen_convolution_fourier D mu hD hmu h h.integrable w,
      schwartzElliptic_fourier b D mu f w]
    have hp : (mu+4*Real.pi^2*D*‖w‖^2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
    have hp' : ((mu+4*Real.pi^2*D*‖w‖^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
    exact mul_div_cancel_left₀ _ hp'
  have hfF : Integrable (𝓕 f) := (SchwartzMap.fourierTransformCLM ℂ f).integrable
  have hhF : Integrable (𝓕 (complexConvolution g h)) := he.symm ▸ hfF
  calc
    complexConvolution g h = 𝓕⁻ (𝓕 (complexConvolution g h)) := (hc.fourier_inversion hi hhF).symm
    _ = 𝓕⁻ (𝓕 f) := congrArg Real.fourierIntegralInv he
    _ = f := f.continuous.fourier_inversion f.integrable hfF


private theorem schwartz_convolution_integrable_at (f : V → ℂ) (hf : Integrable f)
    (g : SchwartzMap V ℂ) (x : V) : Integrable (fun t => f t*g (x-t)) := by
  apply (hf.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 g)).mono'
    (hf.aestronglyMeasurable.mul (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  filter_upwards [] with t
  change ‖f t*g (x-t)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ g (x-t)) (norm_nonneg _)

private theorem schwartz_convolution_derivative_integrable (f : V → ℂ) (hf : Integrable f)
    (g : SchwartzMap V ℂ) (x : V) :
    Integrable (fun t => (f t) • fderiv ℝ (g : V → ℂ) (x-t)) := by
  let dg := SchwartzMap.fderivCLM ℂ g
  apply (hf.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 dg)).mono'
    (hf.aestronglyMeasurable.smul (dg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  filter_upwards [] with t
  change ‖f t • dg (x-t)‖ ≤ _
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
    (SchwartzMap.norm_le_seminorm ℝ dg (x-t)) (norm_nonneg _))

 theorem complexConvolution_schwartz_hasFDerivAt (f : V → ℂ) (hf : Integrable f)
    (g : SchwartzMap V ℂ) (x : V) :
    HasFDerivAt (complexConvolution f g)
      (∫ t, (f t) • fderiv ℝ (g : V → ℂ) (x-t)) x := by
  let dg := SchwartzMap.fderivCLM ℂ g
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => f t*g (x-t)) (F' := fun x t => (f t) • fderiv ℝ (g : V → ℂ) (x-t))
    (bound := fun t => ‖f t‖*SchwartzMap.seminorm ℝ 0 0 dg) (by norm_num : (0:ℝ)<1)
  · filter_upwards [] with y
    exact (schwartz_convolution_integrable_at f hf g y).aestronglyMeasurable
  · exact schwartz_convolution_integrable_at f hf g x
  · exact (schwartz_convolution_derivative_integrable f hf g x).aestronglyMeasurable
  · filter_upwards [] with t
    intro y _
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_le_seminorm ℝ dg (y-t)) (norm_nonneg _))
  · exact hf.norm.mul_const _
  · filter_upwards [] with t
    intro y _
    have h := (g.differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub (hasFDerivAt_const t y))).const_smul (f t)
    simpa only [sub_zero,ContinuousLinearMap.comp_id,smul_eq_mul,Function.comp_apply,id_eq] using h

 theorem complexConvolution_schwartz_directional (f : V → ℂ) (hf : Integrable f)
    (g : SchwartzMap V ℂ) (x v : V) :
    fderiv ℝ (complexConvolution f g) x v =
      complexConvolution f (SchwartzMap.pderivCLM ℂ v g) x := by
  rw [(complexConvolution_schwartz_hasFDerivAt f hf g x).fderiv,
    ContinuousLinearMap.integral_apply (schwartz_convolution_derivative_integrable f hf g x)]
  rfl

 theorem killedGreen_schwartz_equation (b : OrthonormalBasis ι ℝ V)
    (D mu : ℝ) (hD : 0 < D) (hmu : 0 < mu) (f : SchwartzMap V ℂ) (x : V) :
    let u := complexConvolution (fun y : V => (euclideanKilledGreen D mu y : ℂ)) f
    (mu : ℂ)*u x-(D : ℂ)*(∑ i, fderiv ℝ (fun y => fderiv ℝ u y (b i)) x (b i)) = f x := by
  let G : V → ℂ := fun y => (euclideanKilledGreen D mu y : ℂ)
  have hG : Integrable G := (euclideanKilledGreen_integrable D mu hD hmu).ofReal
  dsimp only
  have he (i : ι) : (fun y => fderiv ℝ (complexConvolution G f) y (b i)) =
      complexConvolution G (SchwartzMap.pderivCLM ℂ (b i) f) := by
    funext y
    exact complexConvolution_schwartz_directional G hG f y (b i)
  change (mu : ℂ)*complexConvolution G f x-(D : ℂ)*
    (∑ i, fderiv ℝ (fun y => fderiv ℝ (complexConvolution G f) y (b i)) x (b i)) = _
  simp_rw [he,complexConvolution_schwartz_directional G hG]
  have hs : ∑ i, complexConvolution G
      (SchwartzMap.pderivCLM ℂ (b i) (SchwartzMap.pderivCLM ℂ (b i) f)) x =
      complexConvolution G (schwartzLaplacian b f) x := by
    unfold complexConvolution
    rw [← integral_finset_sum _ (fun i _ => schwartz_convolution_integrable_at G hG _ x)]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [schwartzLaplacian,schwartz_sum_apply,Finset.mul_sum]
  rw [hs]
  have hi : (mu : ℂ)*complexConvolution G f x-(D : ℂ)*complexConvolution G (schwartzLaplacian b f) x =
      complexConvolution G (schwartzElliptic b D mu f) x := by
    unfold complexConvolution
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub ((schwartz_convolution_integrable_at G hG f x).const_mul _)
        ((schwartz_convolution_integrable_at G hG (schwartzLaplacian b f) x).const_mul _)]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [schwartzElliptic,SchwartzMap.sub_apply,SchwartzMap.smul_apply,smul_eq_mul]
    ring
  rw [hi]
  exact congrFun (killedGreen_schwartz_resolvent b D mu hD hmu f) x

end
end TongWorld
