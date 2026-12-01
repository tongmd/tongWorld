import Mathlib

/-! # Positive transfer operators, their logarithms, and unitary continuation

The operator logarithm and exponential below are mathlib's continuous functional
calculus and Banach-algebra exponential, not diagonal scalar substitutes.
Invertibility is needed for a bounded logarithm; in finite dimension it follows
from injectivity. The injective infinite-dimensional, unbounded-log case is a
separate spectral-measure/domain theorem and is not asserted by this module.
-/
namespace TongWorld
open scoped InnerProductSpace

section CStar
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem positive_invertible_spectrum (T : A) (hT : 0 ≤ T) (hu : IsUnit T) :
    ∀ x ∈ spectrum ℝ T, 0 < x := by
  intro x hx
  have hnonneg : 0 ≤ x := spectrum_nonneg_of_nonneg hT hx
  have hne : x ≠ 0 := by
    intro he
    exact (spectrum.zero_not_mem_iff ℝ).mpr hu (he ▸ hx)
  exact lt_of_le_of_ne hnonneg hne.symm

noncomputable def transferGenerator (a : ℝ) (T : A) : A :=
  -(a⁻¹ • CFC.log T)

theorem transferGenerator_selfAdjoint (a : ℝ) (T : A) :
    IsSelfAdjoint (transferGenerator a T) := by
  have hr : IsSelfAdjoint (a⁻¹ : ℝ) := by rfl
  exact (hr.smul IsSelfAdjoint.log).neg

theorem transferGenerator_nonnegative (a : ℝ) (ha : 0 < a) (T : A)
    (hT : 0 ≤ T) (hcontract : ‖T‖ ≤ 1) : 0 ≤ transferGenerator a T := by
  nontriviality A
  have hlog : CFC.log T ≤ 0 := by
    apply cfc_nonpos
    intro x hx
    apply Real.log_nonpos (spectrum_nonneg_of_nonneg hT hx)
    exact (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hcontract)
  exact neg_nonneg.mpr (smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) hlog)

theorem transferGenerator_recovers (a : ℝ) (ha : a ≠ 0) (T : A)
    (hT : 0 ≤ T) (hu : IsUnit T) :
    NormedSpace.exp ℝ ((-a) • transferGenerator a T) = T := by
  have he : (-a) • transferGenerator a T = CFC.log T := by
    simp [transferGenerator, smul_smul, ha]
  rw [he]
  exact CFC.exp_log T (positive_invertible_spectrum T hT hu) (.of_nonneg hT)

theorem transferGenerator_powers (a : ℝ) (ha : a ≠ 0) (T : A)
    (hT : 0 ≤ T) (hu : IsUnit T) (n : ℕ) :
    NormedSpace.exp ℝ ((-(n : ℝ) * a) • transferGenerator a T) = T ^ n := by
  have hs : (-(n : ℝ) * a) • transferGenerator a T =
      n • ((-a) • transferGenerator a T) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    ring
  rw [hs, NormedSpace.exp_nsmul, transferGenerator_recovers a ha T hT hu]

noncomputable def positiveEvolution (H : A) (s : ℝ) : A :=
  NormedSpace.exp ℝ ((-s) • H)

noncomputable def unitaryEvolution (H : A) (t : ℝ) : A :=
  NormedSpace.exp ℝ (t • ((-Complex.I) • H))

theorem positiveEvolution_semigroup (H : A) (s t : ℝ) :
    positiveEvolution H (s + t) = positiveEvolution H s * positiveEvolution H t := by
  unfold positiveEvolution
  rw [neg_add, add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl H).smul_left (-s) |>.smul_right (-t))

theorem positiveEvolution_positive (H : A) (hH : IsSelfAdjoint H) (s : ℝ) :
    0 ≤ positiveEvolution H s := by
  apply IsSelfAdjoint.exp_nonneg
  exact (show IsSelfAdjoint (-s : ℝ) from rfl).smul hH

theorem unitaryEvolution_unitary (H : A) (hH : IsSelfAdjoint H) (t : ℝ) :
    unitaryEvolution H t ∈ unitary A := by
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  simp only [star_smul, star_trivial, hH.star_eq, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, smul_neg, neg_smul]

theorem unitaryEvolution_group (H : A) (s t : ℝ) :
    unitaryEvolution H (s + t) = unitaryEvolution H s * unitaryEvolution H t := by
  unfold unitaryEvolution
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute
    ((Commute.refl ((-Complex.I) • H)).smul_left s |>.smul_right t)

/-- The actual operator exponential is differentiable in operator norm. -/
theorem unitaryEvolution_hasDerivAt (H : A) (t : ℝ) :
    HasDerivAt (unitaryEvolution H) (((-Complex.I) • H) * unitaryEvolution H t) t :=
  hasDerivAt_exp_smul_const' _ _

noncomputable def gibbsOperator (β Z : ℝ) (H : A) : A :=
  Z⁻¹ • NormedSpace.exp ℝ ((-β) • H)

/-- Exact finite/bounded Gibbs modular generator, including its scalar
normalization term. Positivity of Z is its genuine partition-function premise. -/
theorem gibbs_modular_generator (β Z : ℝ) (hZ : 0 < Z) (H : A)
    (hH : IsSelfAdjoint H) :
    -CFC.log (gibbsOperator β Z H) = β • H + (Real.log Z) • (1 : A) := by
  have hβ : IsSelfAdjoint ((-β) • H) :=
    (show IsSelfAdjoint (-β : ℝ) from rfl).smul hH
  have he : 0 ≤ NormedSpace.exp ℝ ((-β) • H) := hβ.exp_nonneg
  have hu : IsUnit (NormedSpace.exp ℝ ((-β) • H)) := NormedSpace.isUnit_exp ℝ _
  rw [gibbsOperator, CFC.log_smul _ (positive_invertible_spectrum _ he hu)
    (inv_pos.mpr hZ) (hβ.exp ℝ), CFC.log_exp _ hβ]
  simp [Real.log_inv, Algebra.algebraMap_eq_smul_one, neg_add, neg_smul, add_comm]

end CStar

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem unitaryEvolution_norm (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) (ψ : E) :
    ‖unitaryEvolution H t ψ‖ = ‖ψ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (unitaryEvolution_unitary H hH t) ψ

/-- Schrödinger evolution for actual Hilbert-space vectors, obtained by
evaluating the operator-norm derivative rather than assuming a state equation. -/
theorem unitaryState_hasDerivAt (H : E →L[ℂ] E) (ψ : E) (t : ℝ) :
    HasDerivAt (fun s => unitaryEvolution H s ψ)
      ((-Complex.I) • H (unitaryEvolution H t ψ)) t := by
  let ev := (ContinuousLinearMap.apply ℂ E ψ).restrictScalars ℝ
  have hd := ev.hasFDerivAt.comp_hasDerivAt t (unitaryEvolution_hasDerivAt H t)
  simpa [ev, ContinuousLinearMap.mul_apply] using hd

theorem unitaryState_schrodinger (H : E →L[ℂ] E) (ψ : E) (t : ℝ) :
    Complex.I • deriv (fun s => unitaryEvolution H s ψ) t =
      H (unitaryEvolution H t ψ) := by
  rw [(unitaryState_hasDerivAt H ψ t).deriv, smul_smul]
  simp [Complex.I_sq]

end Hilbert

section FiniteHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

/-- Finite-dimensional injectivity supplies the invertibility needed above;
it is not imposed as an independent strengthening of the transfer hypothesis. -/
theorem finite_injective_operator_isUnit (T : E →L[ℂ] E) (hinj : Function.Injective T) :
    IsUnit T := by
  have hsurj : Function.Surjective T := LinearMap.surjective_of_injective hinj
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨⟨T, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · ext x
    exact e.apply_symm_apply x
  · ext x
    exact e.symm_apply_apply x

theorem finite_transfer_reconstruction (a : ℝ) (ha : 0 < a) (T : E →L[ℂ] E)
    (hT : T.IsPositive) (hinj : Function.Injective T) (hcontract : ‖T‖ ≤ 1) :
    IsSelfAdjoint (transferGenerator a T) ∧ 0 ≤ transferGenerator a T ∧
    (∀ n : ℕ, NormedSpace.exp ℝ ((-(n : ℝ) * a) • transferGenerator a T) = T ^ n) ∧
    (∀ t : ℝ, unitaryEvolution (transferGenerator a T) t ∈ unitary (E →L[ℂ] E)) := by
  have hp : 0 ≤ T := (ContinuousLinearMap.nonneg_iff_isPositive T).mpr hT
  have hu := finite_injective_operator_isUnit T hinj
  exact ⟨transferGenerator_selfAdjoint a T,
    transferGenerator_nonnegative a ha T hp hcontract,
    transferGenerator_powers a ha.ne' T hp hu,
    unitaryEvolution_unitary _ (transferGenerator_selfAdjoint a T)⟩

end FiniteHilbert
end TongWorld
