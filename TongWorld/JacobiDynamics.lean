import TongWorld.CurvedGeodesics
import TongWorld.PhysicalConsequences

/-! # Jacobi dynamics and the constructed mechanical clock

The mass metric and potential are actual differentiable fields. The local
mechanical clock is an integral with positive derivative, and its inverse is
constructed by the inverse function theorem. -/
namespace TongWorld
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The time read by a positive lapse along a parameterized curve. -/
def lapseClock (e : ℝ → ℝ) (a t : ℝ) : ℝ := ∫ s in a..t, e s

/-- A continuous positive lapse constructs an actual locally invertible clock.
The inverse derivative is proved throughout its open target. -/
theorem lapse_clock_local_inverse (e : ℝ → ℝ) (he : Continuous e)
    (hp : ∀ s, 0 < e s) (a s : ℝ) :
    ∃ F : PartialHomeomorph ℝ ℝ, (F : ℝ → ℝ) = lapseClock e a ∧ s ∈ F.source ∧
      ∀ t ∈ F.target, HasDerivAt F.symm (e (F.symm t))⁻¹ t := by
  have hd : HasStrictDerivAt (lapseClock e a) (e s) s := he.integral_hasStrictDerivAt a s
  let H := hd.hasStrictFDerivAt_equiv (hp s).ne'
  let F := H.toPartialHomeomorph (lapseClock e a)
  have hF : (F : ℝ → ℝ) = lapseClock e a := H.toPartialHomeomorph_coe
  refine ⟨F,hF,H.mem_toPartialHomeomorph_source,?_⟩
  intro t ht
  apply F.hasDerivAt_symm ht (hp (F.symm t)).ne'
  rw [hF]
  exact (he.integral_hasStrictDerivAt a (F.symm t)).hasDerivAt

/-- Pointwise lapse elimination lifts to the actual path action and its global
minimum among all continuous positive lapse fields. -/
theorem jacobi_lapse_action_minimum (kinetic W : ℝ → ℝ)
    (hk : Continuous kinetic) (hW : Continuous W)
    (hkp : ∀ s, 0 < kinetic s) (hWp : ∀ s, 0 < W s) (a b : ℝ) (hab : a ≤ b) :
    let e := fun s => Real.sqrt (kinetic s/W s)
    Continuous e ∧ (∀ s, 0 < e s) ∧
    (∫ s in a..b, kinetic s/e s+W s*e s) = (∫ s in a..b, 2*Real.sqrt (kinetic s*W s)) ∧
    ∀ e' : ℝ → ℝ, Continuous e' → (∀ s, 0 < e' s) →
      (∫ s in a..b, kinetic s/e s+W s*e s) ≤ (∫ s in a..b, kinetic s/e' s+W s*e' s) := by
  dsimp only
  have heq : (∫ s in a..b, kinetic s/Real.sqrt (kinetic s/W s)+W s*Real.sqrt (kinetic s/W s)) =
      (∫ s in a..b, 2*Real.sqrt (kinetic s*W s)) := by
    apply intervalIntegral.integral_congr
    intro s _
    exact (positive_lapse_minimizer (kinetic s) (W s) (hkp s) (hWp s)).2.1
  refine ⟨(hk.div hW (fun r => (hWp r).ne')).sqrt,
    (fun r => Real.sqrt_pos.mpr (div_pos (hkp r) (hWp r))),heq,?_⟩
  intro e' he' hp
  rw [heq]
  apply intervalIntegral.integral_mono_on hab
    ((continuous_const.mul (hk.mul hW).sqrt).intervalIntegrable a b)
    (((hk.div he' (fun s => (hp s).ne')).add (hW.mul he')).intervalIntegrable a b)
  intro s _
  exact (positive_lapse_bound (kinetic s) (W s) (e' s) (hkp s).le (hWp s) (hp s)).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The clock inverse gives actual first and second derivatives of the same
reparameterized curve. The acceleration is not supplied as an independent field. -/
theorem lapse_reparameterized_derivatives
    (e e' : ℝ → ℝ) (he : Continuous e) (hp : ∀ s, 0 < e s)
    (hde : ∀ s, HasDerivAt e (e' s) s) (q v acc : ℝ → E)
    (hq : ∀ s, HasDerivAt q (v s) s) (hv : ∀ s, HasDerivAt v (acc s) s) (a s : ℝ) :
    ∃ F : PartialHomeomorph ℝ ℝ, (F : ℝ → ℝ) = lapseClock e a ∧ s ∈ F.source ∧
      ∀ t ∈ F.target,
        HasDerivAt (fun u => q (F.symm u)) ((e (F.symm t))⁻¹ • v (F.symm t)) t ∧
        HasDerivAt (deriv (fun u => q (F.symm u)))
          (((e (F.symm t))⁻¹)^2 • acc (F.symm t) -
            (e' (F.symm t)*((e (F.symm t))⁻¹)^3) • v (F.symm t)) t := by
  obtain ⟨F,hF,hs,hInv⟩ := lapse_clock_local_inverse e he hp a s
  have hfirst (t : ℝ) (ht : t ∈ F.target) :
      HasDerivAt (fun u => q (F.symm u)) ((e (F.symm t))⁻¹ • v (F.symm t)) t := by
    simpa only [Function.comp_def] using (hq (F.symm t)).scomp t (hInv t ht)
  refine ⟨F,hF,hs,fun t ht => ⟨hfirst t ht,?_⟩⟩
  have hec := (hde (F.symm t)).comp t (hInv t ht)
  have hvc := (hv (F.symm t)).scomp t (hInv t ht)
  have hU := (hec.inv (hp (F.symm t)).ne').smul hvc
  have hU' : HasDerivAt (fun u => (e (F.symm u))⁻¹ • v (F.symm u))
      (((e (F.symm t))⁻¹)^2 • acc (F.symm t) -
        (e' (F.symm t)*((e (F.symm t))⁻¹)^3) • v (F.symm t)) t := by
    convert hU using 1
    simp only [Function.comp_apply,smul_smul,div_eq_mul_inv,inv_pow]
    module
  apply hU'.congr_of_eventuallyEq
  filter_upwards [F.open_target.mem_nhds ht] with u hu
  exact (hfirst u hu).deriv

def jacobiMetric (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ) (energy : ℝ)
    (q : E) : E →L[ℝ] E →L[ℝ] ℝ := (2*(energy-V q)) • g q

def jacobiMetricDerivative (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (dg : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ)
    (dV : E → E →L[ℝ] ℝ) (energy : ℝ) (q : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ((-2 : ℝ) • dV q).smulRight (g q) + (2*(energy-V q)) • dg q

private theorem real_smul_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : E → ℝ) (f : E → F) (c' : E →L[ℝ] ℝ) (f' : E →L[ℝ] F) (x : E)
    (hc : HasFDerivAt (𝕜 := ℝ) c c' x) (hf : HasFDerivAt (𝕜 := ℝ) f f' x) :
    HasFDerivAt (𝕜 := ℝ) (fun y => c y • f y) (c x • f' + c'.smulRight (f x)) x := by
  exact hc.smul hf

/-- The conformally rescaled Jacobi metric has the displayed actual derivative. -/
theorem jacobiMetric_hasFDerivAt
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (dg : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ)
    (dV : E → E →L[ℝ] ℝ) (energy : ℝ)
    (hg : ∀ q, HasFDerivAt (𝕜 := ℝ) g (dg q) q) (hV : ∀ q, HasFDerivAt (𝕜 := ℝ) V (dV q) q) (q : E) :
    HasFDerivAt (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (jacobiMetric g V energy) (jacobiMetricDerivative g dg V dV energy q) q := by
  have hw : HasFDerivAt (𝕜 := ℝ) (fun x => 2*(energy-V x)) ((-2 : ℝ) • dV q) q := by
    simpa only [smul_neg,neg_smul] using ((hV q).const_sub energy).const_mul 2
  have hd := real_smul_hasFDerivAt (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (fun x => 2*(energy-V x)) g ((-2 : ℝ) • dV q) (dg q) q hw (hg q)
  convert hd using 1
  ext z u v
  simp only [jacobiMetricDerivative,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

/-- The Jacobi connection equation is exactly the Newton covector equation
under the mechanical velocity and acceleration, at unit Jacobi speed. -/
theorem jacobi_geodesic_newton_iff
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (dg : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ)
    (dV : E → E →L[ℝ] ℝ) (energy : ℝ) (q v acc : E)
    (hw : 0 < energy-V q) (hu : jacobiMetric g V energy q v v = 1) :
    (∀ z, jacobiMetricDerivative g dg V dV energy q v v z + jacobiMetric g V energy q acc z =
      (1/2 : ℝ)*jacobiMetricDerivative g dg V dV energy q z v v) ↔
    (∀ z, g q ((4*(energy-V q)^2) • acc - (4*(energy-V q)*dV q v) • v) z +
      dg q ((2*(energy-V q)) • v) ((2*(energy-V q)) • v) z -
      (1/2 : ℝ)*dg q z ((2*(energy-V q)) • v) ((2*(energy-V q)) • v) = -dV q z) := by
  have hu' : 2*(energy-V q)*g q v v = 1 := by simpa [jacobiMetric] using hu
  simp only [jacobiMetricDerivative,jacobiMetric,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.map_smul,ContinuousLinearMap.map_sub,ContinuousLinearMap.sub_apply,smul_eq_mul]
  constructor
  · intro h z
    have hz := h z
    linear_combination (2*(energy-V q))*hz - (dV q z)*hu'
  · intro h z
    have hz := h z
    have hw' : energy-V q ≠ 0 := hw.ne'
    apply (mul_left_cancel₀ (show 2*(energy-V q) ≠ 0 by positivity))
    linear_combination hz + (dV q z)*hu'

/-- The eliminated lapse equals the derivative of the constructed clock when
the Jacobi geodesic has unit speed. -/
theorem unit_jacobi_lapse
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ) (energy : ℝ) (q v : E)
    (hw : 0 < energy-V q) (hu : jacobiMetric g V energy q v v = 1) :
    Real.sqrt (g q v v/(2*(energy-V q))) = (2*(energy-V q))⁻¹ := by
  have hu' : 2*(energy-V q)*g q v v = 1 := by simpa [jacobiMetric] using hu
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (show 0 < (2*(energy-V q))⁻¹ by positivity)).mpr
  field_simp [show 2*(energy-V q) ≠ 0 by positivity]
  nlinarith

/-- Unit Jacobi speed gives exactly the prescribed mechanical energy. -/
theorem jacobi_mechanical_energy
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ) (energy : ℝ) (q v : E)
    (hu : jacobiMetric g V energy q v v = 1) :
    (1/2 : ℝ)*g q ((2*(energy-V q)) • v) ((2*(energy-V q)) • v) + V q = energy := by
  have hu' : 2*(energy-V q)*g q v v = 1 := by simpa [jacobiMetric] using hu
  simp only [ContinuousLinearMap.map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  linear_combination (energy-V q)*hu'

/-- A unit Jacobi geodesic becomes a genuine fixed-energy mechanical trajectory
in the locally constructed clock. Both the velocity and acceleration in the
Newton equation are derivatives of the same reparameterized path. -/
theorem jacobi_geodesic_mechanical_trajectory
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (dg : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ)
    (dV : E → E →L[ℝ] ℝ) (energy : ℝ)
    (hg : ∀ q, HasFDerivAt (𝕜 := ℝ) g (dg q) q) (hV : ∀ q, HasFDerivAt (𝕜 := ℝ) V (dV q) q)
    (q v acc : ℝ → E) (hq : ∀ s, HasDerivAt q (v s) s) (hv : ∀ s, HasDerivAt v (acc s) s)
    (hw : ∀ s, 0 < energy-V (q s))
    (hunit : ∀ s, jacobiMetric g V energy (q s) (v s) (v s) = 1)
    (hgeo : ∀ s z,
      fderiv ℝ (jacobiMetric g V energy) (q s) (v s) (v s) z +
        jacobiMetric g V energy (q s) (acc s) z =
      (1/2 : ℝ)*fderiv ℝ (jacobiMetric g V energy) (q s) z (v s) (v s)) (a s : ℝ) :
    ∃ F : PartialHomeomorph ℝ ℝ,
      (F : ℝ → ℝ) = lapseClock (fun r => (2*(energy-V (q r)))⁻¹) a ∧ s ∈ F.source ∧
      ∀ t ∈ F.target,
        let Q := fun u => q (F.symm u)
        HasDerivAt Q ((2*(energy-V (Q t))) • v (F.symm t)) t ∧
        HasDerivAt (deriv Q)
          ((4*(energy-V (Q t))^2) • acc (F.symm t) -
            (4*(energy-V (Q t))*dV (Q t) (v (F.symm t))) • v (F.symm t)) t ∧
        (1/2 : ℝ)*g (Q t) (deriv Q t) (deriv Q t) + V (Q t) = energy ∧
        ∀ z, g (Q t) (deriv (deriv Q) t) z +
          fderiv ℝ g (Q t) (deriv Q t) (deriv Q t) z -
          (1/2 : ℝ)*fderiv ℝ g (Q t) z (deriv Q t) (deriv Q t) = -dV (Q t) z := by
  let e : ℝ → ℝ := fun r => (2*(energy-V (q r)))⁻¹
  let ep : ℝ → ℝ := fun r => 2*dV (q r) (v r)*(e r)^2
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun r => (hq r).continuousAt)
  have hVc : Continuous V := (show Differentiable ℝ V from fun x => (hV x).differentiableAt).continuous
  have he : Continuous e := by
    apply (continuous_const.mul (continuous_const.sub (hVc.comp hqc))).inv₀
    intro r
    exact (mul_pos (by norm_num) (hw r)).ne'
  have hp (r : ℝ) : 0 < e r := inv_pos.mpr (mul_pos (by norm_num) (hw r))
  have hde (r : ℝ) : HasDerivAt e (ep r) r := by
    have hdV : HasDerivAt (fun z => V (q z)) (dV (q r) (v r)) r := by
      convert (hV (q r)).comp_hasDerivAt r (hq r) using 1
    have hd := (((hasDerivAt_const r energy).sub hdV).const_mul 2).inv
      (mul_pos (by norm_num) (hw r)).ne'
    convert hd using 1
    dsimp [ep,e]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  obtain ⟨F,hF,hs,hderiv⟩ := lapse_reparameterized_derivatives e ep he hp hde q v acc hq hv a s
  refine ⟨F,hF,hs,?_⟩
  intro t ht
  dsimp only
  have hvel : HasDerivAt (fun u => q (F.symm u))
      ((2*(energy-V (q (F.symm t)))) • v (F.symm t)) t := by
    simpa only [e,inv_inv] using (hderiv t ht).1
  have hep (r : ℝ) : ep r*((e r)⁻¹)^3 = 4*(energy-V (q r))*dV (q r) (v r) := by
    dsimp [ep,e]
    simp only [inv_inv]
    field_simp [(hw r).ne']
    ring
  have hacc : HasDerivAt (deriv (fun u => q (F.symm u)))
      ((4*(energy-V (q (F.symm t)))^2) • acc (F.symm t) -
        (4*(energy-V (q (F.symm t)))*dV (q (F.symm t)) (v (F.symm t))) • v (F.symm t)) t := by
    convert (hderiv t ht).2 using 1
    rw [hep]
    simp only [e,inv_inv]
    module
  refine ⟨hvel,hacc,?_,?_⟩
  · rw [hvel.deriv]
    exact jacobi_mechanical_energy g V energy (q (F.symm t)) (v (F.symm t)) (hunit _)
  · intro z
    have hgf : fderiv ℝ g (q (F.symm t)) = dg (q (F.symm t)) :=
      HasFDerivAt.fderiv (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
        (f := g) (f' := dg (q (F.symm t))) (x := q (F.symm t)) (hg _)
    rw [hvel.deriv,hacc.deriv,hgf]
    apply (jacobi_geodesic_newton_iff g dg V dV energy (q (F.symm t))
      (v (F.symm t)) (acc (F.symm t)) (hw _) (hunit _)).mp ?_ z
    intro w
    have h := hgeo (F.symm t) w
    have hGf : fderiv ℝ (jacobiMetric g V energy) (q (F.symm t)) =
        jacobiMetricDerivative g dg V dV energy (q (F.symm t)) :=
      HasFDerivAt.fderiv (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
        (f := jacobiMetric g V energy)
        (f' := jacobiMetricDerivative g dg V dV energy (q (F.symm t)))
        (x := q (F.symm t)) (jacobiMetric_hasFDerivAt g dg V dV energy hg hV _)
    rwa [hGf] at h

end
end TongWorld
