import TongWorld.PredictiveEncoding

/-! # Exact word statistics of the coherent predictive encoder

Each step attaches a fresh output-zero ancilla, applies the actual unitary,
and takes the indicated orthogonal output slice. Branches remain unnormalized,
so their squared norms are the probabilities of the complete output words.
-/
namespace TongWorld
noncomputable section

def attachOutputZero (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 4) :=
  !₂[v 0,0,v 1,0]

theorem attachOutputZero_smul (a : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    attachOutputZero (a • v) = a • attachOutputZero v := by
  ext k
  fin_cases k <;> simp [attachOutputZero]

theorem outputSlice_smul (a : ℂ) (v : EuclideanSpace ℂ (Fin 4)) (j : Fin 2) :
    outputSlice (a • v) j = a • outputSlice v j := by
  fin_cases j <;> ext k <;> fin_cases k <;> simp [outputSlice]

theorem attachOutputZero_signal (r s : ℝ) (i : Fin 2) :
    attachOutputZero (predictiveSignal r s i) = predictiveInput r s i := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [attachOutputZero,predictiveSignal,predictiveInput]

def measuredWordBranch
    (U : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4)) :
    List (Fin 2) → EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)
  | [],v => v
  | j :: word,v => measuredWordBranch U word (outputSlice (U (attachOutputZero v)) j)

theorem measuredWordBranch_smul
    (U : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4))
    (word : List (Fin 2)) (a : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    measuredWordBranch U word (a • v) = a • measuredWordBranch U word v := by
  induction word generalizing v with
  | nil => rfl
  | cons j word ih =>
    simp only [measuredWordBranch,attachOutputZero_smul,map_smul,outputSlice_smul,ih]

def binaryMarkovWordProbability (p : ℝ) : Fin 2 → List (Fin 2) → ℝ
  | _,[] => 1
  | i,j :: word => (if i = j then p else 1-p)*binaryMarkovWordProbability p j word

/-- A single constructed unitary produces every finite word probability of
the binary Markov chain, through actual iterated output-measurement branches. -/
theorem binary_predictive_word_statistics (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ U : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4),
      ∀ (word : List (Fin 2)) (i : Fin 2),
        ‖measuredWordBranch U word (predictiveSignal (Real.sqrt p) (Real.sqrt (1-p)) i)‖^2 =
          binaryMarkovWordProbability p i word := by
  obtain ⟨U,hU⟩ := binary_predictive_unitary p hp hp1
  refine ⟨U,?_⟩
  have hnorm : (Real.sqrt p)^2+(Real.sqrt (1-p))^2 = 1 := by
    rw [Real.sq_sqrt hp,Real.sq_sqrt (sub_nonneg.mpr hp1)]
    ring
  intro word
  induction word with
  | nil =>
    intro i
    simp only [measuredWordBranch,binaryMarkovWordProbability,
      predictive_signal_norm _ _ hnorm,one_pow]
  | cons j word ih =>
    intro i
    simp only [measuredWordBranch,binaryMarkovWordProbability]
    rw [attachOutputZero_signal,(hU i j).1,measuredWordBranch_smul,norm_smul,mul_pow,ih]
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]
    split_ifs <;> linarith

end
end TongWorld
