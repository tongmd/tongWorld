import TongWorld.FisherFields
import TongWorld.FieldStationarity
import TongWorld.QuadraticVariation
import TongWorld.CoordinateBridge

/-! # The complete amplitude and phase action

Time is coordinate zero and spatial coordinates are successors. Both variations
are derivatives of the actual spacetime integral. Boundary terms are derived
from the box integration theorem, and smooth tests give pointwise equations. -/
namespace TongWorld
open MeasureTheory
open scoped BigOperators ContDiff
noncomputable section

private theorem weighted_square_variation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w f g : X → ℝ)
    (hff : Integrable (fun x => w x * f x ^ 2) μ)
    (hfg : Integrable (fun x => w x * (f x * g x)) μ)
    (hgg : Integrable (fun x => w x * g x ^ 2) μ) :
    HasDerivAt (fun ε => ∫ x, w x * (f x + ε * g x)^2 ∂μ)
      (2 * ∫ x, w x * (f x * g x) ∂μ) 0 := by
  have he (ε : ℝ) : (∫ x, w x * (f x + ε * g x)^2 ∂μ) =
      (∫ x, w x * f x^2 ∂μ) + (2*ε)*(∫ x, w x*(f x*g x) ∂μ) +
        ε^2*(∫ x, w x*g x^2 ∂μ) := by
    have hp : (fun x => w x * (f x + ε*g x)^2) =
        fun x => (w x*f x^2+(2*ε)*(w x*(f x*g x)))+ε^2*(w x*g x^2) := by
      funext x
      ring
    have hs := integral_add (hff.add (hfg.const_mul (2*ε))) (hgg.const_mul (ε^2))
    simp only [Pi.add_apply] at hs
    rw [hp, hs, integral_add hff (hfg.const_mul (2*ε)), integral_const_mul, integral_const_mul]
  simp_rw [he]
  have hd := ((hasDerivAt_const (0 : ℝ) (∫ x, w x*f x^2 ∂μ)).add
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (∫ x, w x*(f x*g x) ∂μ))).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∫ x, w x*g x^2 ∂μ))
  convert hd using 1
  simp

private theorem box_weighted_square_variation {n : ℕ} (a b : Fin n → ℝ)
    (w f g : (Fin n → ℝ) → ℝ) (hw : Continuous w) (hf : Continuous f) (hg : Continuous g) :
    HasDerivAt (fun ε => ∫ x in Set.Icc a b, w x*(f x+ε*g x)^2)
      (2*∫ x in Set.Icc a b, w x*(f x*g x)) 0 :=
  weighted_square_variation _ w f g (hw.mul (hf.pow 2)).integrableOn_Icc
    (hw.mul (hf.mul hg)).integrableOn_Icc (hw.mul (hg.pow 2)).integrableOn_Icc

/-- The full spacetime action, with spatial Fisher energy in amplitude variables. -/
def twoFieldAction {n : ℕ} (a b : Fin (n+1) → ℝ) (m κ : ℝ)
    (V R S : (Fin (n+1) → ℝ) → ℝ) : ℝ :=
  (∫ x in Set.Icc a b, (partialD S 0 x + V x)*R x^2) +
    (2*m)⁻¹ * (∑ i : Fin n, ∫ x in Set.Icc a b, (partialD S i.succ x)^2*R x^2) +
    4*κ * ∑ i : Fin n, ∫ x in Set.Icc a b, (partialD R i.succ x)^2

def amplitudeResidual {n : ℕ} (m κ : ℝ) (V R S : (Fin (n+1) → ℝ) → ℝ)
    (x : Fin (n+1) → ℝ) : ℝ :=
  R x * (partialD S 0 x + (2*m)⁻¹ * (∑ i : Fin n, (partialD S i.succ x)^2) + V x) -
    4*κ * ∑ i : Fin n, partialD (partialD R i.succ) i.succ x

def phaseResidual {n : ℕ} (m : ℝ) (R S : (Fin (n+1) → ℝ) → ℝ)
    (x : Fin (n+1) → ℝ) : ℝ :=
  partialD (fun y => R y^2) 0 x + m⁻¹ * ∑ i : Fin n,
    partialD (fun y => R y^2 * partialD S i.succ y) i.succ x

private theorem amplitude_raw {n : ℕ} (a b : Fin (n+1) → ℝ) (m κ : ℝ)
    (V R S η : (Fin (n+1) → ℝ) → ℝ) (hV : Continuous V)
    (hR : ContDiff ℝ 1 R) (hS : ContDiff ℝ 1 S) (hη : ContDiff ℝ 1 η) :
    HasDerivAt (fun ε => twoFieldAction a b m κ V (fun x => R x+ε*η x) S)
      (2*(∫ x in Set.Icc a b, (partialD S 0 x+V x)*(R x*η x)) +
        (2*m)⁻¹ * (∑ i : Fin n, 2*(∫ x in Set.Icc a b, (partialD S i.succ x)^2*(R x*η x))) +
        4*κ * ∑ i : Fin n, 2*(∫ x in Set.Icc a b, partialD R i.succ x*partialD η i.succ x)) 0 := by
  have h₁ := box_weighted_square_variation a b (fun x => partialD S 0 x+V x) R η
    ((continuous_partialD S hS 0).add hV) hR.continuous hη.continuous
  have h₂ := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    box_weighted_square_variation a b (fun x => (partialD S (Fin.succ i) x)^2) R η
      ((continuous_partialD S hS i.succ).pow 2) hR.continuous hη.continuous)
  have h₃ := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    integral_square_affine_hasDerivAt (volume.restrict (Set.Icc a b))
      (partialD R (Fin.succ i)) (partialD η i.succ)
      ((continuous_partialD R hR i.succ).pow 2).integrableOn_Icc
      ((continuous_partialD R hR i.succ).mul (continuous_partialD η hη i.succ)).integrableOn_Icc
      ((continuous_partialD η hη i.succ).pow 2).integrableOn_Icc)
  have hd := (h₁.add (h₂.const_mul ((2*m)⁻¹))).add (h₃.const_mul (4*κ))
  convert hd using 1
  funext ε
  unfold twoFieldAction
  simp_rw [partialD_add_const_mul R η (hR.differentiable (by norm_num))
    (hη.differentiable (by norm_num))]

private theorem phase_raw {n : ℕ} (a b : Fin (n+1) → ℝ) (m κ : ℝ)
    (V R S χ : (Fin (n+1) → ℝ) → ℝ) (hV : Continuous V)
    (hR : ContDiff ℝ 1 R) (hS : ContDiff ℝ 1 S) (hχ : ContDiff ℝ 1 χ) :
    HasDerivAt (fun ε => twoFieldAction a b m κ V R (fun x => S x+ε*χ x))
      ((∫ x in Set.Icc a b, R x^2*partialD χ 0 x) +
        (2*m)⁻¹ * ∑ i : Fin n, 2*(∫ x in Set.Icc a b,
          R x^2*(partialD S i.succ x*partialD χ i.succ x))) 0 := by
  have h₁ : HasDerivAt (fun ε => ∫ x in Set.Icc a b,
      (partialD (fun y => S y+ε*χ y) 0 x+V x)*R x^2)
      (∫ x in Set.Icc a b, R x^2*partialD χ 0 x) 0 := by
    have he (ε : ℝ) : (∫ x in Set.Icc a b,
        (partialD (fun y => S y+ε*χ y) 0 x+V x)*R x^2) =
        (∫ x in Set.Icc a b, (partialD S 0 x+V x)*R x^2) +
          ε*(∫ x in Set.Icc a b, R x^2*partialD χ 0 x) := by
      simp_rw [partialD_add_const_mul S χ (hS.differentiable (by norm_num))
        (hχ.differentiable (by norm_num))]
      have hp : (fun x => (partialD S 0 x+ε*partialD χ 0 x+V x)*R x^2) =
          fun x => (partialD S 0 x+V x)*R x^2 + ε*(R x^2*partialD χ 0 x) := by
        funext x
        ring
      rw [hp, integral_add (((continuous_partialD S hS 0).add hV).mul
        (hR.continuous.pow 2)).integrableOn_Icc
        (((hR.continuous.pow 2).mul (continuous_partialD χ hχ 0)).integrableOn_Icc.const_mul ε),
        integral_const_mul]
    simp_rw [he]
    convert (hasDerivAt_const (0 : ℝ) (∫ x in Set.Icc a b,
      (partialD S 0 x+V x)*R x^2)).add ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ x in Set.Icc a b, R x^2*partialD χ 0 x)) using 1
    simp
  have h₂ := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    box_weighted_square_variation a b (fun x => R x^2) (partialD S (Fin.succ i))
      (partialD χ i.succ) (hR.continuous.pow 2) (continuous_partialD S hS i.succ)
      (continuous_partialD χ hχ i.succ))
  have hd := (h₁.add (h₂.const_mul ((2*m)⁻¹))).add_const
    (4*κ * ∑ i : Fin n, ∫ x in Set.Icc a b, (partialD R i.succ x)^2)
  convert hd using 1
  funext ε
  unfold twoFieldAction
  simp_rw [partialD_add_const_mul S χ (hS.differentiable (by norm_num))
    (hχ.differentiable (by norm_num)), mul_comm (R _^2)]

/-- Independent amplitude variation of the complete spacetime action. -/
theorem twoFieldAction_amplitude_variation {n : ℕ} (a b : Fin (n+1) → ℝ)
    (hab : a ≤ b) (m κ : ℝ) (V R S η : (Fin (n+1) → ℝ) → ℝ)
    (hV : Continuous V) (hR : ContDiff ℝ 2 R) (hS : ContDiff ℝ 1 S)
    (hη : ContDiff ℝ 1 η)
    (hb : ∀ i x, x i = a i ∨ x i = b i → η x = 0) :
    HasDerivAt (fun ε => twoFieldAction a b m κ V (fun x => R x+ε*η x) S)
      (2*∫ x in Set.Icc a b, η x*amplitudeResidual m κ V R S x) 0 := by
  have hR₁ : ContDiff ℝ 1 R := hR.of_le (by norm_num)
  have hiA := (((continuous_partialD S hS 0).add hV).mul
    (hR.continuous.mul hη.continuous)).integrableOn_Icc (μ := volume) (a := a) (b := b)
  have hiB (i : Fin n) := (((continuous_partialD S hS i.succ).pow 2).mul
    (hR.continuous.mul hη.continuous)).integrableOn_Icc (μ := volume) (a := a) (b := b)
  have hiC (i : Fin n) := (hη.continuous.mul
    (continuous_partialD _ (contDiff_partialD R hR i.succ) i.succ)).integrableOn_Icc (μ := volume) (a := a) (b := b)
  have hiBs : IntegrableOn (fun x => ∑ i : Fin n, (partialD S i.succ x)^2*(R x*η x))
      (Set.Icc a b) := integrable_finset_sum _ (fun i _ => hiB i)
  have hiCs : IntegrableOn (fun x => ∑ i : Fin n, η x*partialD (partialD R i.succ) i.succ x)
      (Set.Icc a b) := integrable_finset_sum _ (fun i _ => hiC i)
  have he (x : Fin (n+1) → ℝ) : η x*amplitudeResidual m κ V R S x =
      ((partialD S 0 x+V x)*(R x*η x) +
        (2*m)⁻¹ * ∑ i : Fin n, (partialD S i.succ x)^2*(R x*η x)) -
        4*κ * ∑ i : Fin n, η x*partialD (partialD R i.succ) i.succ x := by
    unfold amplitudeResidual
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hexp : (∫ x in Set.Icc a b, η x*amplitudeResidual m κ V R S x) =
      ((∫ x in Set.Icc a b, (partialD S 0 x+V x)*(R x*η x)) +
        (2*m)⁻¹ * ∑ i : Fin n, ∫ x in Set.Icc a b, (partialD S i.succ x)^2*(R x*η x)) -
        4*κ * ∑ i : Fin n, ∫ x in Set.Icc a b, η x*partialD (partialD R i.succ) i.succ x := by
    simp_rw [he]
    have hs := integral_sub (hiA.add (hiBs.const_mul ((2*m)⁻¹))) (hiCs.const_mul (4*κ))
    simp only [Pi.add_apply] at hs
    rw [hs, integral_add hiA (hiBs.const_mul _), integral_const_mul, integral_const_mul,
      integral_finset_sum _ (fun i _ => hiB i), integral_finset_sum _ (fun i _ => hiC i)]
  have hip (i : Fin n) := box_integration_by_parts a b hab (partialD R i.succ) η
    (contDiff_partialD R hR i.succ) hη i.succ (hb i.succ)
  have hd := amplitude_raw a b m κ V R S η hV hR₁ hS hη
  simp_rw [hip] at hd
  convert hd using 1
  rw [hexp, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib]
  ring

/-- Independent phase variation of the complete spacetime action. -/
theorem twoFieldAction_phase_variation {n : ℕ} (a b : Fin (n+1) → ℝ)
    (hab : a ≤ b) (m κ : ℝ) (V R S χ : (Fin (n+1) → ℝ) → ℝ)
    (hV : Continuous V) (hR : ContDiff ℝ 1 R) (hS : ContDiff ℝ 2 S)
    (hχ : ContDiff ℝ 1 χ)
    (hb : ∀ i x, x i = a i ∨ x i = b i → χ x = 0) :
    HasDerivAt (fun ε => twoFieldAction a b m κ V R (fun x => S x+ε*χ x))
      (-(∫ x in Set.Icc a b, χ x*phaseResidual m R S x)) 0 := by
  have hS₁ : ContDiff ℝ 1 S := hS.of_le (by norm_num)
  have hρ : ContDiff ℝ 1 (fun x => R x^2) := hR.pow 2
  have hflux (i : Fin n) : ContDiff ℝ 1 (fun x => R x^2*partialD S i.succ x) :=
    hρ.mul (contDiff_partialD S hS i.succ)
  have hiA := (hχ.continuous.mul (continuous_partialD _ hρ 0)).integrableOn_Icc (μ := volume) (a := a) (b := b)
  have hiB (i : Fin n) := (hχ.continuous.mul
    (continuous_partialD _ (hflux i) i.succ)).integrableOn_Icc (μ := volume) (a := a) (b := b)
  have hiBs : IntegrableOn (fun x => ∑ i : Fin n,
      χ x*partialD (fun y => R y^2*partialD S i.succ y) i.succ x) (Set.Icc a b) :=
    integrable_finset_sum _ (fun i _ => hiB i)
  have he (x : Fin (n+1) → ℝ) : χ x*phaseResidual m R S x =
      χ x*partialD (fun y => R y^2) 0 x + m⁻¹ * ∑ i : Fin n,
        χ x*partialD (fun y => R y^2*partialD S i.succ y) i.succ x := by
    unfold phaseResidual
    rw [← Finset.mul_sum]
    ring
  have hexp : (∫ x in Set.Icc a b, χ x*phaseResidual m R S x) =
      (∫ x in Set.Icc a b, χ x*partialD (fun y => R y^2) 0 x) +
        m⁻¹ * ∑ i : Fin n, ∫ x in Set.Icc a b,
          χ x*partialD (fun y => R y^2*partialD S i.succ y) i.succ x := by
    simp_rw [he]
    rw [integral_add hiA (hiBs.const_mul _), integral_const_mul,
      integral_finset_sum _ (fun i _ => hiB i)]
  have hip₀ := box_integration_by_parts a b hab (fun x => R x^2) χ hρ hχ 0 (hb 0)
  have hip (i : Fin n) : (∫ x in Set.Icc a b,
      R x^2*(partialD S i.succ x*partialD χ i.succ x)) =
      -(∫ x in Set.Icc a b, χ x*partialD (fun y => R y^2*partialD S i.succ y) i.succ x) := by
    simpa only [mul_assoc] using box_integration_by_parts a b hab
      (fun x => R x^2*partialD S i.succ x) χ (hflux i) hχ i.succ (hb i.succ)
  have hd := phase_raw a b m κ V R S χ hV hR hS₁ hχ
  simp_rw [hip₀, hip] at hd
  convert hd using 1
  rw [hexp]
  simp_rw [mul_neg]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [mul_inv_rev]
  ring

private theorem test_boundary_zero {n : ℕ} (a b : Fin (n+1) → ℝ)
    (g : (Fin (n+1) → ℝ) → ℝ) (ht : tsupport g ⊆ openBox a b) :
    ∀ i x, x i = a i ∨ x i = b i → g x = 0 := by
  intro i x hx
  apply image_eq_zero_of_nmem_tsupport
  intro hxg
  have hi := ht hxg i (Set.mem_univ i)
  rcases hx with hx | hx
  · exact (ne_of_gt hi.1) hx
  · exact (ne_of_lt hi.2) hx

/-- Stationarity in both genuine fields gives both Euler--Lagrange equations
pointwise throughout the open spacetime box. -/
theorem twoFieldAction_stationary_equations {n : ℕ} (a b : Fin (n+1) → ℝ)
    (hab : a ≤ b) (m κ : ℝ) (V R S : (Fin (n+1) → ℝ) → ℝ)
    (hV : Continuous V) (hR : ContDiff ℝ 2 R) (hS : ContDiff ℝ 2 S)
    (hamp : ∀ η, ContDiff ℝ 1 η →
      (∀ i x, x i = a i ∨ x i = b i → η x = 0) →
      HasDerivAt (fun ε => twoFieldAction a b m κ V (fun x => R x+ε*η x) S) 0 0)
    (hphase : ∀ χ, ContDiff ℝ 1 χ →
      (∀ i x, x i = a i ∨ x i = b i → χ x = 0) →
      HasDerivAt (fun ε => twoFieldAction a b m κ V R (fun x => S x+ε*χ x)) 0 0) :
    ∀ x ∈ openBox a b, amplitudeResidual m κ V R S x = 0 ∧ phaseResidual m R S x = 0 := by
  have hR₁ : ContDiff ℝ 1 R := hR.of_le (by norm_num)
  have hS₁ : ContDiff ℝ 1 S := hS.of_le (by norm_num)
  have hca : Continuous (amplitudeResidual m κ V R S) := by
    unfold amplitudeResidual
    exact (hR.continuous.mul (((continuous_partialD S hS₁ 0).add
      (continuous_const.mul (continuous_finset_sum _ (fun i _ =>
        (continuous_partialD S hS₁ i.succ).pow 2)))).add hV)).sub
      (continuous_const.mul (continuous_finset_sum _ (fun i _ =>
        continuous_partialD _ (contDiff_partialD R hR i.succ) i.succ)))
  have hcp : Continuous (phaseResidual m R S) := by
    unfold phaseResidual
    exact (continuous_partialD _ (hR₁.pow 2) 0).add
      (continuous_const.mul (continuous_finset_sum _ (fun i _ =>
        continuous_partialD _ ((hR₁.pow 2).mul (contDiff_partialD S hS i.succ)) i.succ)))
  have hA := box_fundamental_lemma a b _ hca (by
    intro g hg _ ht
    have hg₁ : ContDiff ℝ 1 g := contDiff_infty.mp hg 1
    have hb := test_boundary_zero a b g ht
    have hz := (twoFieldAction_amplitude_variation a b hab m κ V R S g hV hR hS₁ hg₁ hb).unique
      (hamp g hg₁ hb)
    linarith)
  have hP := box_fundamental_lemma a b _ hcp (by
    intro g hg _ ht
    have hg₁ : ContDiff ℝ 1 g := contDiff_infty.mp hg 1
    have hb := test_boundary_zero a b g ht
    have hz := (twoFieldAction_phase_variation a b hab m κ V R S g hV hR₁ hS hg₁ hb).unique
      (hphase g hg₁ hb)
    linarith)
  exact fun x hx => ⟨hA x hx, hP x hx⟩

/-- The split integral defining the action equals its usual single-integral
Lagrangian, including only spatial derivatives in both quadratic terms. -/
theorem twoFieldAction_eq_integral {n : ℕ} (a b : Fin (n+1) → ℝ) (m κ : ℝ)
    (V R S : (Fin (n+1) → ℝ) → ℝ) (hV : Continuous V)
    (hR : ContDiff ℝ 1 R) (hS : ContDiff ℝ 1 S) :
    twoFieldAction a b m κ V R S = ∫ x in Set.Icc a b,
      R x^2*(partialD S 0 x+(2*m)⁻¹*(∑ i : Fin n, (partialD S i.succ x)^2)+V x) +
        4*κ*(∑ i : Fin n, (partialD R i.succ x)^2) := by
  have hiA := (((continuous_partialD S hS 0).add hV).mul (hR.continuous.pow 2)).integrableOn_Icc
    (μ := volume) (a := a) (b := b)
  have hiB (i : Fin n) := (((continuous_partialD S hS i.succ).pow 2).mul
    (hR.continuous.pow 2)).integrableOn_Icc (μ := volume) (a := a) (b := b)
  have hiC (i : Fin n) := ((continuous_partialD R hR i.succ).pow 2).integrableOn_Icc (μ := volume) (a := a) (b := b)
  have hiBs : IntegrableOn (fun x => ∑ i : Fin n, (partialD S i.succ x)^2*R x^2) (Set.Icc a b) :=
    integrable_finset_sum _ (fun i _ => hiB i)
  have hiCs : IntegrableOn (fun x => ∑ i : Fin n, (partialD R i.succ x)^2) (Set.Icc a b) :=
    integrable_finset_sum _ (fun i _ => hiC i)
  have hs := integral_add (hiA.add (hiBs.const_mul ((2*m)⁻¹))) (hiCs.const_mul (4*κ))
  simp only [Pi.add_apply] at hs
  rw [twoFieldAction, ← integral_finset_sum _ (fun i _ => hiB i),
    ← integral_finset_sum _ (fun i _ => hiC i), ← integral_const_mul, ← integral_const_mul,
    ← integral_add hiA (hiBs.const_mul _),
    ← hs]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.sum_mul]
  ring

def densityPhaseAction {n : ℕ} (a b : Fin (n+1) → ℝ) (m κ : ℝ)
    (V ρ S : (Fin (n+1) → ℝ) → ℝ) : ℝ :=
  ∫ x in Set.Icc a b,
    ρ x*(partialD S 0 x+(2*m)⁻¹*(∑ i : Fin n, (partialD S i.succ x)^2)+V x) +
      κ*(∑ i : Fin n, (partialD ρ i.succ x)^2)/ρ x

/-- Exact equality with the density action on a nonvanishing amplitude patch.
Nonvanishing is required only on the actual integration box. -/
theorem densityPhaseAction_amplitude {n : ℕ} (a b : Fin (n+1) → ℝ) (m κ : ℝ)
    (V R S : (Fin (n+1) → ℝ) → ℝ) (hV : Continuous V)
    (hR : ContDiff ℝ 1 R) (hS : ContDiff ℝ 1 S)
    (hr : ∀ x ∈ Set.Icc a b, R x ≠ 0) :
    densityPhaseAction a b m κ V (fun x => R x^2) S = twoFieldAction a b m κ V R S := by
  rw [twoFieldAction_eq_integral a b m κ V R S hV hR hS]
  unfold densityPhaseAction
  have hd (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
      partialD (fun y => R y^2) i x = 2*R x*partialD R i x := by
    simp only [pow_two]
    rw [partialD_mul R R (hR.differentiable (by norm_num)) (hR.differentiable (by norm_num))]
    ring

  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simp only [hd]
  have he : (∑ i : Fin n, (2*R x*partialD R i.succ x)^2)/(R x)^2 =
      4*(∑ i : Fin n, (partialD R i.succ x)^2) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hr x hx]
    ring
  rw [mul_div_assoc, he]
  ring

end
end TongWorld
