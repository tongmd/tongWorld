import TongWorld.ThermalOperator

/-! # The phase and time rescaling in finite Gibbs modular flow -/
namespace TongWorld

section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem unitaryEvolution_scalar_shift (H : A) (r t : ℝ) :
    unitaryEvolution (H + r • 1) t =
      Complex.exp ((-Complex.I) * (t : ℂ) * (r : ℂ)) • unitaryEvolution H t := by
  let z : ℂ := (-Complex.I) * (t : ℂ) * (r : ℂ)
  have he : t • ((-Complex.I) • (H + r • (1 : A))) =
      z • (1 : A) + t • ((-Complex.I) • H) := by
    simp only [← Complex.coe_smul, smul_add, smul_smul]
    dsimp [z]
    module
  have hc : Commute (z • (1 : A)) (t • ((-Complex.I) • H)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  have hs : NormedSpace.exp ℝ (z • (1 : A)) = Complex.exp z • (1 : A) := by
    rw [NormedSpace.exp_eq_exp ℝ ℂ, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
      Algebra.algebraMap_eq_smul_one]
  unfold unitaryEvolution
  rw [he, NormedSpace.exp_add_of_commute hc, hs, smul_mul_assoc, one_mul]

theorem unitaryEvolution_time_rescale (H : A) (β s : ℝ) :
    unitaryEvolution (β • H) s = unitaryEvolution H (β * s) := by
  unfold unitaryEvolution
  congr 1
  simp only [← Complex.coe_smul, smul_smul, Complex.ofReal_mul]
  congr 1
  ring

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [Nontrivial E]

/-- Exact phase-rescaled modular dynamics for the actual normalized finite
Gibbs operator. The scalar phase is displayed rather than suppressed by ∼. -/
theorem finiteGibbs_modular_flow (β s : ℝ) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) :
    unitaryEvolution (-CFC.log (gibbsOperator β (finiteGibbsPartition β H hH) H)) s =
      Complex.exp ((-Complex.I) * (s : ℂ) * (Real.log (finiteGibbsPartition β H hH) : ℂ)) •
        unitaryEvolution H (β * s) := by
  rw [finiteGibbs_modular_identity β H hH, unitaryEvolution_scalar_shift,
    unitaryEvolution_time_rescale]

end
end TongWorld
