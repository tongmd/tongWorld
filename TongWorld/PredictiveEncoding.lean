import TongWorld.HilbertEncoding

/-! # The coherent binary predictive encoder with an actual ancilla unitary

Coordinates of the four-dimensional space are ordered (memory, output) as
(0,0),(0,1),(1,0),(1,1). Thus outputSlice is the actual orthogonal output
measurement, with its unnormalized memory state retained.
-/
namespace TongWorld
open scoped BigOperators InnerProductSpace

noncomputable def predictiveSignal (r s : ℝ) (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  if i = 0 then !₂[(r : ℂ), (s : ℂ)] else !₂[(s : ℂ), (r : ℂ)]

noncomputable def predictiveInput (r s : ℝ) (i : Fin 2) : EuclideanSpace ℂ (Fin 4) :=
  if i = 0 then !₂[(r : ℂ), 0, (s : ℂ), 0] else !₂[(s : ℂ), 0, (r : ℂ), 0]

noncomputable def predictiveOutput (r s : ℝ) (i : Fin 2) : EuclideanSpace ℂ (Fin 4) :=
  if i = 0 then !₂[((r * r : ℝ) : ℂ), (s * s : ℂ), (r * s : ℂ), (s * r : ℂ)]
  else !₂[(s * r : ℂ), (r * s : ℂ), (s * s : ℂ), (r * r : ℂ)]

noncomputable def outputSlice (v : EuclideanSpace ℂ (Fin 4)) (j : Fin 2) :
    EuclideanSpace ℂ (Fin 2) :=
  if j = 0 then !₂[v 0, v 2] else !₂[v 1, v 3]

set_option maxHeartbeats 1000000 in
theorem predictive_gram (r s : ℝ) (hnorm : r ^ 2 + s ^ 2 = 1) (i j : Fin 2) :
    ⟪predictiveInput r s i, predictiveInput r s j⟫_ℂ =
      ⟪predictiveOutput r s i, predictiveOutput r s j⟫_ℂ := by
  have hsquare : (r ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hnorm]; norm_num
  have hmul : r * s * (r ^ 2 + s ^ 2) = r * s := by rw [hnorm]; ring
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [predictiveInput, predictiveOutput, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_succ, Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
    nlinarith

theorem predictive_output_slice (r s : ℝ) (i j : Fin 2) :
    outputSlice (predictiveOutput r s i) j =
      ((if i = j then r else s : ℝ) : ℂ) • predictiveSignal r s j := by
  fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>
    simp [outputSlice, predictiveOutput, predictiveSignal, mul_comm]

theorem predictive_signal_norm (r s : ℝ) (hnorm : r ^ 2 + s ^ 2 = 1) (i : Fin 2) :
    ‖predictiveSignal r s i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  fin_cases i <;> simp [predictiveSignal, Fin.sum_univ_two, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, hnorm, add_comm]

/-- The exact encoder exists even at p=1/2, where the two signal vectors
coincide. Measuring the output gives probability P(j|i) and memory σ_j. -/
theorem binary_predictive_unitary (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ U : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4),
      ∀ i j : Fin 2,
        outputSlice (U (predictiveInput (Real.sqrt p) (Real.sqrt (1 - p)) i)) j =
          ((Real.sqrt (if i = j then p else 1 - p) : ℝ) : ℂ) •
            predictiveSignal (Real.sqrt p) (Real.sqrt (1 - p)) j ∧
        ‖outputSlice (U (predictiveInput (Real.sqrt p) (Real.sqrt (1 - p)) i)) j‖ ^ 2 =
          if i = j then p else 1 - p := by
  have hnorm : (Real.sqrt p) ^ 2 + (Real.sqrt (1 - p)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hp, Real.sq_sqrt (sub_nonneg.mpr hp1)]
    ring
  obtain ⟨U, hU⟩ := gram_unitary_extension
    (predictiveInput (Real.sqrt p) (Real.sqrt (1 - p)))
    (predictiveOutput (Real.sqrt p) (Real.sqrt (1 - p)))
    (predictive_gram _ _ hnorm)
  refine ⟨U, fun i j => ?_⟩
  rw [hU, predictive_output_slice]
  constructor
  · split_ifs <;> rfl
  · rw [norm_smul, predictive_signal_norm _ _ hnorm, mul_one]
    split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hp, Real.sq_sqrt (sub_nonneg.mpr hp1)]

end TongWorld
