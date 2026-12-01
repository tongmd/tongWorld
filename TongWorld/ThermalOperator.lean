import TongWorld.SpectralFinite

/-! # The actual finite Gibbs partition and normalized modular state -/
namespace TongWorld
open scoped BigOperators

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

noncomputable def energyBasis (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) :
    OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH).eigenvectorBasis rfl

noncomputable def energyLevel (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (i : Fin (Module.finrank ℂ E)) : ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH).eigenvalues rfl i

theorem energyBasis_eigenvector (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (i : Fin (Module.finrank ℂ E)) :
    H (energyBasis H hH i) = (energyLevel H hH i : ℂ) • energyBasis H hH i :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH).apply_eigenvectorBasis rfl i

noncomputable def finiteGibbsPartition (β : ℝ) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) : ℝ :=
  ∑ i, Real.exp (-β * energyLevel H hH i)

theorem finiteGibbsPartition_pos [Nontrivial E] (β : ℝ) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) : 0 < finiteGibbsPartition β H hH := by
  letI : Nonempty (Fin (Module.finrank ℂ E)) := ⟨⟨0, Module.finrank_pos⟩⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem trace_of_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (T : E →L[ℂ] E) (e : ι → ℂ)
    (he : ∀ i, T (b i) = e i • b i) :
    LinearMap.trace ℂ E T.toLinearMap = ∑ i, e i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply, he]

/-- The partition is the trace of the actual operator exponential. -/
theorem finiteGibbsPartition_trace (β : ℝ) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) :
    LinearMap.trace ℂ E (NormedSpace.exp ℝ ((-β) • H)).toLinearMap =
      (finiteGibbsPartition β H hH : ℂ) := by
  have he (i : Fin (Module.finrank ℂ E)) :
      NormedSpace.exp ℝ ((-β) • H) (energyBasis H hH i) =
        (Real.exp (-β * energyLevel H hH i) : ℂ) • energyBasis H hH i := by
    have hact : ((-β) • H) (energyBasis H hH i) =
        ((-β * energyLevel H hH i : ℝ) : ℂ) • energyBasis H hH i := by
      rw [ContinuousLinearMap.smul_apply, energyBasis_eigenvector]
      rw [← Complex.coe_smul, smul_smul, Complex.ofReal_mul]
    rw [NormedSpace.exp_eq_exp ℝ ℂ, operator_exp_eigenvector _ _ _ hact]
    rw [Complex.ofReal_exp]
  rw [trace_of_eigenbasis (energyBasis H hH).toBasis _ _ he]
  simp [finiteGibbsPartition]

theorem finiteGibbs_trace_one [Nontrivial E] (β : ℝ) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) :
    LinearMap.trace ℂ E (gibbsOperator β (finiteGibbsPartition β H hH) H).toLinearMap = 1 := by
  have hZ := finiteGibbsPartition_pos β H hH
  change LinearMap.trace ℂ E
    ((finiteGibbsPartition β H hH)⁻¹ • (NormedSpace.exp ℝ ((-β) • H)).toLinearMap) = 1
  rw [← Complex.coe_smul, map_smul, finiteGibbsPartition_trace β H hH,
    smul_eq_mul, ← Complex.ofReal_mul]
  simp [hZ.ne']

set_option synthInstance.maxHeartbeats 100000 in
/-- The normalized Gibbs operator is positive and invertible (faithful). -/
theorem finiteGibbs_positive_invertible [Nontrivial E] (β : ℝ) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) :
    0 ≤ gibbsOperator β (finiteGibbsPartition β H hH) H ∧
      IsUnit (gibbsOperator β (finiteGibbsPartition β H hH) H) := by
  have hZ := finiteGibbsPartition_pos β H hH
  have hself : IsSelfAdjoint ((-β) • H) :=
    (show IsSelfAdjoint (-β : ℝ) from rfl).smul hH
  constructor
  · exact smul_nonneg (inv_nonneg.mpr hZ.le) hself.exp_nonneg
  · rw [gibbsOperator, Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hZ.ne')).map
      (algebraMap ℝ (E →L[ℂ] E))).mul (NormedSpace.isUnit_exp ℝ _)

/-- The normalization constant is now the derived positive trace, rather than
an independent parameter. -/
theorem finiteGibbs_modular_identity [Nontrivial E] (β : ℝ) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) :
    -CFC.log (gibbsOperator β (finiteGibbsPartition β H hH) H) =
      β • H + Real.log (finiteGibbsPartition β H hH) • (1 : E →L[ℂ] E) :=
  gibbs_modular_generator β _ (finiteGibbsPartition_pos β H hH) H hH

end
end TongWorld
