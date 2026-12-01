import TongWorld.CoordinateBridge
import TongWorld.KleinGordonWKB
import TongWorld.TensorContractions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Eikonal characteristics and the free-particle action

The velocity is the raised gradient of the actual phase. Differentiating the
mass-shell equation and using symmetry of its actual Hessian makes this
velocity constant along its characteristic curves. In length coordinates and
signature (+---), the negative-gradient orientation gives dS = -m c² dτ.
-/
namespace TongWorld
open Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section
variable {n : ℕ}

/-- The physical orientation for a phase exp(i S / ℏ). -/
def eikonalVelocity (σ : Fin n → ℝ) (m : ℝ)
    (S : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -(σ i * partialD S i x) / m

private theorem eikonal_linear_expansion (L : (Fin n → ℝ) →L[ℝ] ℝ)
    (v : Fin n → ℝ) : L v = ∑ i, v i * L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (Pi.single i (v i) : Fin n → ℝ) = v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j
    by_cases hj : j = i <;> simp [hj,Pi.single_apply]
  rw [he,map_smul]
  rfl

private theorem eikonal_phase_square (σ : Fin n → ℝ) (S : (Fin n → ℝ) → ℝ)
    (hS : Differentiable ℝ S) (x : Fin n → ℝ) :
    phaseMetricSquare σ S x = ∑ i, σ i * partialD S i x ^ 2 := by
  unfold phaseMetricSquare
  simp_rw [coordinateDeriv_eq_partialD S hS]

private theorem eikonal_square_partial (σ : Fin n → ℝ) (S : (Fin n → ℝ) → ℝ)
    (hS : ContDiff ℝ 2 S) (i : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => ∑ j, σ j * partialD S j y ^ 2) i x =
      2 * ∑ j, σ j * partialD S j x * partialD (partialD S j) i x := by
  have hd (j : Fin n) : Differentiable ℝ (partialD S j) :=
    (contDiff_partialD S hS j).differentiable (by norm_num)
  rw [partialD_sum _ (fun j => (hd j).pow 2 |>.const_mul (σ j)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hp := ((hd j x).hasFDerivAt.mul (hd j x).hasFDerivAt).const_mul (σ j)
  change (fderiv ℝ (fun y => σ j * partialD S j y ^ 2) x) (Pi.single i 1) = _
  simp only [pow_two]
  rw [hp.fderiv]
  simp [partialD]
  ring

/-- The derivative of the actual phase gradient vanishes in its own raised
momentum direction, as a consequence of a locally constant mass shell. -/
theorem eikonal_hessian_characteristic (σ : Fin n → ℝ) (S : (Fin n → ℝ) → ℝ)
    (hS : ContDiff ℝ 2 S) (M : ℝ) (x : Fin n → ℝ)
    (heik : phaseMetricSquare σ S =ᶠ[𝓝 x] fun _ => M) (i : Fin n) :
    ∑ j, σ j * partialD S j x * partialD (partialD S i) j x = 0 := by
  have he : (fun y => ∑ j, σ j * partialD S j y ^ 2) =ᶠ[𝓝 x] fun _ => M := by
    filter_upwards [heik] with y hy
    simpa [eikonal_phase_square σ S (hS.differentiable (by norm_num)) y] using hy
  have hz : partialD (fun y => ∑ j, σ j * partialD S j y ^ 2) i x = 0 := by
    change (fderiv ℝ (fun y => ∑ j, σ j * partialD S j y ^ 2) x) (Pi.single i 1) = 0
    rw [he.fderiv_eq (𝕜 := ℝ)]
    simp
  rw [eikonal_square_partial σ S hS i x] at hz
  have hc : (∑ j, σ j * partialD S j x * partialD (partialD S j) i x) = 0 := by linarith
  simpa only [partialD_commute S hS i] using hc

/-- Every characteristic has zero acceleration in the constant metric.
Both derivatives are taken from the given curve; the defining ray equation
only prescribes its first derivative by the actual phase gradient. -/
theorem eikonal_ray_zero_acceleration (σ : Fin n → ℝ) (m : ℝ)
    (S : (Fin n → ℝ) → ℝ) (hS : ContDiff ℝ 2 S)
    (q : ℝ → (Fin n → ℝ)) (t M : ℝ)
    (heik : phaseMetricSquare σ S =ᶠ[𝓝 (q t)] fun _ => M)
    (hq : ∀ᶠ u in 𝓝 t, HasDerivAt q (eikonalVelocity σ m S (q u)) u) :
    HasDerivAt (deriv q) 0 t := by
  have hqt := Filter.Eventually.self_of_nhds hq
  have hv : HasDerivAt (fun u => eikonalVelocity σ m S (q u)) 0 t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hd := ((contDiff_partialD S hS i).differentiable (by norm_num) (q t)).hasFDerivAt
    have hc := (hd.comp_hasDerivAt t hqt).const_mul (-(σ i)/m)
    have hz : fderiv ℝ (partialD S i) (q t) (eikonalVelocity σ m S (q t)) = 0 := by
      rw [eikonal_linear_expansion]
      change (∑ j, (-(σ j * partialD S j (q t))/m) * partialD (partialD S i) j (q t)) = 0
      calc
        _ = -(∑ j, σ j * partialD S j (q t) * partialD (partialD S i) j (q t))/m := by
          rw [← Finset.sum_neg_distrib,Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [eikonal_hessian_characteristic σ S hS M (q t) heik i]; simp
    rw [hz] at hc
    convert hc using 1
    · funext u
      dsimp [eikonalVelocity]
      ring
    · simp
  apply hv.congr_of_eventuallyEq
  filter_upwards [hq] with u hu
  exact hu.deriv

/-- The characteristic parameter has metric speed c, so it is proper time
in signature (+---) length coordinates. -/
theorem eikonal_ray_metric_speed (σ : Fin n → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (m c : ℝ) (hm : m ≠ 0) (S : (Fin n → ℝ) → ℝ)
    (hS : Differentiable ℝ S) (q : ℝ → (Fin n → ℝ)) (t : ℝ)
    (heik : phaseMetricSquare σ S (q t) = m^2*c^2)
    (hq : HasDerivAt q (eikonalVelocity σ m S (q t)) t) :
    (∑ i, σ i * (deriv q t i)^2) = c^2 := by
  rw [hq.deriv]
  have he (i : Fin n) : σ i * (eikonalVelocity σ m S (q t) i)^2 =
      (σ i * partialD S i (q t)^2)/m^2 := by
    dsimp [eikonalVelocity]
    rw [div_pow,neg_sq,mul_pow,hσ i,one_mul]
    ring
  simp_rw [he]
  rw [← Finset.sum_div,← eikonal_phase_square σ S hS,heik]
  field_simp

/-- Phase accumulation is the actual derivative of S composed with the ray. -/
theorem eikonal_ray_phase_derivative (σ : Fin n → ℝ) (m c : ℝ) (hm : m ≠ 0)
    (S : (Fin n → ℝ) → ℝ) (hS : Differentiable ℝ S)
    (q : ℝ → (Fin n → ℝ)) (t : ℝ)
    (heik : phaseMetricSquare σ S (q t) = m^2*c^2)
    (hq : HasDerivAt q (eikonalVelocity σ m S (q t)) t) :
    HasDerivAt (fun u => S (q u)) (-m*c^2) t := by
  have hd := (hS (q t)).hasFDerivAt.comp_hasDerivAt t hq
  convert hd using 1
  rw [eikonal_linear_expansion]
  change -m*c^2 = ∑ i, (-(σ i * partialD S i (q t))/m) * partialD S i (q t)
  have he : (∑ i, (-(σ i * partialD S i (q t))/m) * partialD S i (q t)) =
      -(phaseMetricSquare σ S (q t))/m := by
    rw [eikonal_phase_square σ S hS]
    rw [← Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,heik]
  field_simp
  ring

/-- The phase difference equals the free-particle proper-time action along
an actual characteristic, including the integral of its metric speed. -/
theorem eikonal_ray_action (σ : Fin n → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (m c a b : ℝ) (hm : m ≠ 0) (hc : 0 < c)
    (S : (Fin n → ℝ) → ℝ) (hS : Differentiable ℝ S)
    (q : ℝ → (Fin n → ℝ))
    (heik : ∀ t ∈ Set.uIcc a b, phaseMetricSquare σ S (q t) = m^2*c^2)
    (hq : ∀ t ∈ Set.uIcc a b, HasDerivAt q (eikonalVelocity σ m S (q t)) t) :
    S (q b)-S (q a) = -m*c^2*(b-a) ∧
    (∫ t in a..b, -m*c*Real.sqrt (∑ i, σ i*(deriv q t i)^2)) = S (q b)-S (q a) := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => eikonal_ray_phase_derivative σ m c hm S hS q t (heik t ht) (hq t ht))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -m*c^2) volume a b)
  constructor
  · rw [intervalIntegral.integral_const] at hf
    change (b-a)*(-m*c^2) = _ at hf
    linarith
  · rw [← hf]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [eikonal_ray_metric_speed σ hσ m c hm S hS q t (heik t ht) (hq t ht),
      Real.sqrt_sq hc.le]
    ring


private theorem eikonal_restriction_regular (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (i : Fin n) (x : Fin n → ℝ) :
    Differentiable ℝ (fun r => f (Function.update x i r)) ∧
      Differentiable ℝ (deriv (fun r => f (Function.update x i r))) := by
  have hc : ContDiff ℝ 2 (fun r => f (Function.update x i r)) :=
    hf.comp (contDiff_update 2 x i)
  have hd : ContDiff ℝ 1 (deriv (fun r => f (Function.update x i r))) :=
    (contDiff_succ_iff_deriv.mp hc).2.2
  exact ⟨hc.differentiable (by norm_num), hd.differentiable (by norm_num)⟩

/-- Direct composition of the WKB residual limit with its characteristic
flow. The resulting trajectories are timelike, inertial, and accumulate the
actual free-particle action. The smooth extensions are global, while the
nonzero amplitude, eikonal equation and trajectory are local to open patches. -/
theorem kleinGordon_wkb_free_particle
    (σ : Fin n → ℝ) (hσ : ∀ i, σ i^2 = 1) (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (R S : (Fin n → ℝ) → ℝ) (hR : ContDiff ℝ 2 R) (hS : ContDiff ℝ 2 S)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hRnz : ∀ x ∈ U, R x ≠ 0)
    (hsmall : ∀ x ∈ U, Tendsto
      (fun h : ℝ => (h : ℂ)^2 * kleinGordonResidual σ h (m*c) (polarField h R S) x /
        Complex.exp (Complex.I / (h : ℂ) * (S x : ℂ))) (𝓝[≠] 0) (𝓝 0))
    (q : ℝ → (Fin n → ℝ)) (J : Set ℝ) (hJ : IsOpen J)
    (hpath : ∀ t ∈ J, q t ∈ U)
    (hcurve : ∀ t ∈ J, HasDerivAt q (eikonalVelocity σ m S (q t)) t) :
    (∀ t ∈ J, HasDerivAt (deriv q) 0 t ∧
      (∑ i, σ i*(deriv q t i)^2) = c^2 ∧
      HasDerivAt (fun u => S (q u)) (-m*c^2) t) ∧
    (∀ a b : ℝ, Set.uIcc a b ⊆ J →
      S (q b)-S (q a) = -m*c^2*(b-a) ∧
      (∫ t in a..b, -m*c*Real.sqrt (∑ i, σ i*(deriv q t i)^2)) = S (q b)-S (q a)) := by
  have hE : ∀ x ∈ U, phaseMetricSquare σ S x = m^2*c^2 := by
    intro x hx
    have hr := fun i => eikonal_restriction_regular R hR i x
    have hs := fun i => eikonal_restriction_regular S hS i x
    simpa only [mul_pow] using kleinGordon_eikonal_of_small_residual σ (m*c) R S x
      (hRnz x hx) (fun i => (hr i).1) (fun i => (hs i).1)
      (fun i => (hr i).2) (fun i => (hs i).2) (hsmall x hx)
  have hdS : Differentiable ℝ S := hS.differentiable (by norm_num)
  constructor
  · intro t ht
    have he : phaseMetricSquare σ S =ᶠ[𝓝 (q t)] fun _ => m^2*c^2 := by
      filter_upwards [hU.mem_nhds (hpath t ht)] with x hx
      exact hE x hx
    have hq : ∀ᶠ u in 𝓝 t, HasDerivAt q (eikonalVelocity σ m S (q u)) u := by
      filter_upwards [hJ.mem_nhds ht] with u hu
      exact hcurve u hu
    exact ⟨eikonal_ray_zero_acceleration σ m S hS q t (m^2*c^2) he hq,
      eikonal_ray_metric_speed σ hσ m c hm.ne' S hdS q t (hE _ (hpath t ht)) (hcurve t ht),
      eikonal_ray_phase_derivative σ m c hm.ne' S hdS q t (hE _ (hpath t ht)) (hcurve t ht)⟩
  · intro a b hab
    exact eikonal_ray_action σ hσ m c a b hm.ne' hc S hdS q
      (fun t ht => hE _ (hpath t (hab ht))) (fun t ht => hcurve t (hab ht))

end
end TongWorld
