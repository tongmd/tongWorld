import TongWorld.TwoFieldAction

/-! # From the full field action to the wave equation

The wave field is constructed as R exp(iS/h). All derivatives below are actual
coordinate restrictions, connected to Frechet partials by the checked bridge.
The amplitude is nonzero only at the point where the polar equation is used. -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators ContDiff
noncomputable section

private theorem partialD_square {n : ℕ} (R : (Fin n → ℝ) → ℝ)
    (hR : Differentiable ℝ R) (i : Fin n) (x : Fin n → ℝ) :
    partialD (fun y => R y^2) i x = 2*R x*partialD R i x := by
  simp only [pow_two]
  rw [partialD_mul R R hR hR]
  ring

private theorem phaseResidual_expansion {n : ℕ} (m : ℝ)
    (R S : (Fin (n+1) → ℝ) → ℝ) (hR : ContDiff ℝ 2 R) (hS : ContDiff ℝ 2 S)
    (x : Fin (n+1) → ℝ) :
    phaseResidual m R S x = 2*R x*partialD R 0 x +
      m⁻¹ * (2*R x * (∑ i : Fin n, partialD R i.succ x*partialD S i.succ x) +
        R x^2 * ∑ i : Fin n, partialD (partialD S i.succ) i.succ x) := by
  unfold phaseResidual
  rw [partialD_square R (hR.differentiable (by norm_num))]
  have he (i : Fin n) : partialD (fun y => R y^2*partialD S i.succ y) i.succ x =
      2*R x*(partialD R i.succ x*partialD S i.succ x) +
        R x^2*partialD (partialD S i.succ) i.succ x := by
    rw [partialD_mul _ _ ((hR.differentiable (by norm_num)).pow 2)
      ((contDiff_partialD S hS i.succ).differentiable (by norm_num)),
      partialD_square R (hR.differentiable (by norm_num))]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem restriction_regular {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (i : Fin n) (x : Fin n → ℝ) :
    Differentiable ℝ (fun r => f (Function.update x i r)) ∧
      Differentiable ℝ (deriv (fun r => f (Function.update x i r))) := by
  have hc : ContDiff ℝ 2 (fun r => f (Function.update x i r)) :=
    hf.comp (contDiff_update 2 x i)
  have hd : ContDiff ℝ 1 (deriv (fun r => f (Function.update x i r))) :=
    (contDiff_succ_iff_deriv.mp hc).2.2
  exact ⟨hc.differentiable (by norm_num), hd.differentiable (by norm_num)⟩

private theorem polar_coordinate_first {n : ℕ} (h : ℝ)
    (R S : (Fin n → ℝ) → ℝ) (hR : ContDiff ℝ 2 R) (hS : ContDiff ℝ 2 S)
    (i : Fin n) (x : Fin n → ℝ) :
    coordinateDeriv (polarField h R S) i x =
      Complex.exp (Complex.I/(h : ℂ)*(S x : ℂ)) *
        ((partialD R i x : ℂ) + Complex.I/(h : ℂ)*(R x : ℂ)*(partialD S i x : ℂ)) := by
  have hd := (polarWave_hasDerivAt h (fun r => R (Function.update x i r))
    (fun r => S (Function.update x i r)) (x i) _ _
    (((restriction_regular R hR i x).1 (x i)).hasDerivAt)
    (((restriction_regular S hS i x).1 (x i)).hasDerivAt)).deriv
  change coordinateDeriv (polarField h R S) i x = _ at hd
  have hRi := coordinateDeriv_eq_partialD R (hR.differentiable (by norm_num)) i x
  have hSi := coordinateDeriv_eq_partialD S (hS.differentiable (by norm_num)) i x
  simp only [coordinateDeriv] at hRi hSi
  simpa only [Function.update_eq_self, hRi, hSi] using hd

private theorem polar_spatial_second {n : ℕ} (h : ℝ)
    (R S : (Fin (n+1) → ℝ) → ℝ) (hR : ContDiff ℝ 2 R) (hS : ContDiff ℝ 2 S)
    (x : Fin (n+1) → ℝ) :
    (∑ i : Fin n, coordinateDeriv₂ (polarField h R S) i.succ x) =
      Complex.exp (Complex.I/(h : ℂ)*(S x : ℂ)) *
        ((∑ i : Fin n, partialD (partialD R i.succ) i.succ x : ℝ) +
          2*Complex.I/(h : ℂ) * (∑ i : Fin n, partialD R i.succ x*partialD S i.succ x : ℝ) +
          Complex.I/(h : ℂ)*(R x : ℂ) * (∑ i : Fin n, partialD (partialD S i.succ) i.succ x : ℝ) -
          (R x : ℂ)/(h : ℂ)^2 * (∑ i : Fin n, (partialD S i.succ x)^2 : ℝ)) := by
  let e := Complex.exp (Complex.I/(h : ℂ)*(S x : ℂ))
  have he (i : Fin n) : coordinateDeriv₂ (polarField h R S) i.succ x =
      e*(partialD (partialD R i.succ) i.succ x : ℂ) +
        (e*(2*Complex.I/(h : ℂ)))*(partialD R i.succ x*partialD S i.succ x : ℝ) +
        (e*Complex.I/(h : ℂ)*(R x : ℂ))*(partialD (partialD S i.succ) i.succ x : ℂ) -
        (e*(R x : ℂ)/(h : ℂ)^2)*((partialD S i.succ x)^2 : ℝ) := by
    rw [polarField_coordinate_second h R S i.succ x
      (restriction_regular R hR i.succ x).1 (restriction_regular S hS i.succ x).1
      (restriction_regular R hR i.succ x).2 (restriction_regular S hS i.succ x).2]
    simp only [coordinateDeriv_eq_partialD R (hR.differentiable (by norm_num)),
      coordinateDeriv_eq_partialD S (hS.differentiable (by norm_num)),
      coordinateDeriv₂_eq_partialD₂ R hR, coordinateDeriv₂_eq_partialD₂ S hS]
    dsimp [e]
    push_cast
    ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum]
  dsimp [e]
  ring

/-- The actual two Euler--Lagrange residuals imply the actual complex wave
PDE for the constructed polar field, in every finite spatial dimension. -/
theorem amplitude_phase_residuals_schrodinger {n : ℕ} (h m : ℝ)
    (V R S : (Fin (n+1) → ℝ) → ℝ) (hR : ContDiff ℝ 2 R) (hS : ContDiff ℝ 2 S)
    (hh : h ≠ 0) (hm : m ≠ 0) (x : Fin (n+1) → ℝ) (hr : R x ≠ 0)
    (hamp : amplitudeResidual m (h^2/(8*m)) V R S x = 0)
    (hphase : phaseResidual m R S x = 0) :
    Complex.I*(h : ℂ)*coordinateDeriv (polarField h R S) 0 x +
      (h : ℂ)^2/(2*(m : ℂ)) * (∑ i : Fin n, coordinateDeriv₂ (polarField h R S) i.succ x) -
        (V x : ℂ)*polarField h R S x = 0 := by
  rw [polar_coordinate_first h R S hR hS, polar_spatial_second h R S hR hS]
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hrc : (R x : ℂ) ≠ 0 := by exact_mod_cast hr
  have he : Complex.I*(h : ℂ)*
      (Complex.exp (Complex.I/(h : ℂ)*(S x : ℂ)) *
        ((partialD R 0 x : ℂ)+Complex.I/(h : ℂ)*(R x : ℂ)*(partialD S 0 x : ℂ))) +
      (h : ℂ)^2/(2*(m : ℂ)) *
      (Complex.exp (Complex.I/(h : ℂ)*(S x : ℂ)) *
        ((∑ i : Fin n, partialD (partialD R i.succ) i.succ x : ℝ) +
          2*Complex.I/(h : ℂ) * (∑ i : Fin n, partialD R i.succ x*partialD S i.succ x : ℝ) +
          Complex.I/(h : ℂ)*(R x : ℂ) * (∑ i : Fin n, partialD (partialD S i.succ) i.succ x : ℝ) -
          (R x : ℂ)/(h : ℂ)^2 * (∑ i : Fin n, (partialD S i.succ x)^2 : ℝ))) -
      (V x : ℂ)*polarField h R S x =
      Complex.exp (Complex.I/(h : ℂ)*(S x : ℂ)) *
        (-(amplitudeResidual m (h^2/(8*m)) V R S x : ℂ) +
          Complex.I*(h : ℂ)/(2*(R x : ℂ))*(phaseResidual m R S x : ℂ)) := by
    rw [phaseResidual_expansion m R S hR hS]
    unfold amplitudeResidual polarField
    push_cast
    field_simp [hhc,hmc,hrc]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [he, hamp, hphase]
  simp

/-- Stationarity of the complete amplitude and phase action produces the
Schrodinger equation, with the Fisher coefficient h²/(8m). -/
theorem twoFieldAction_stationary_schrodinger {n : ℕ} (a b : Fin (n+1) → ℝ)
    (hab : a ≤ b) (h m : ℝ) (hh : h ≠ 0) (hm : m ≠ 0)
    (V R S : (Fin (n+1) → ℝ) → ℝ) (hV : Continuous V)
    (hR : ContDiff ℝ 2 R) (hS : ContDiff ℝ 2 S)
    (hamp : ∀ η, ContDiff ℝ 1 η →
      (∀ i x, x i = a i ∨ x i = b i → η x = 0) →
      HasDerivAt (fun ε => twoFieldAction a b m (h^2/(8*m)) V (fun x => R x+ε*η x) S) 0 0)
    (hphase : ∀ χ, ContDiff ℝ 1 χ →
      (∀ i x, x i = a i ∨ x i = b i → χ x = 0) →
      HasDerivAt (fun ε => twoFieldAction a b m (h^2/(8*m)) V R (fun x => S x+ε*χ x)) 0 0) :
    ∀ x ∈ openBox a b, R x ≠ 0 →
      Complex.I*(h : ℂ)*coordinateDeriv (polarField h R S) 0 x +
        (h : ℂ)^2/(2*(m : ℂ)) * (∑ i : Fin n, coordinateDeriv₂ (polarField h R S) i.succ x) -
          (V x : ℂ)*polarField h R S x = 0 := by
  intro x hx hr
  have he := twoFieldAction_stationary_equations a b hab m (h^2/(8*m)) V R S hV hR hS hamp hphase x hx
  exact amplitude_phase_residuals_schrodinger h m V R S hR hS hh hm x hr he.1 he.2

end
end TongWorld
