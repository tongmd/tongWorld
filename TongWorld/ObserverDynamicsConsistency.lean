import TongWorld.EndogenousGeometryAndOS

/-! # Reversible dynamics and a persistent observer record -/

namespace TongWorld

open Matrix
open scoped BigOperators

noncomputable section

/-- The constant vector has eigenvalue one, and the contrast has eigenvalue t. -/
def twoStateTransfer (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1+t)/2, (1-t)/2; (1-t)/2, (1+t)/2]

private theorem twoState_properties (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (twoStateTransfer t).PosSemidef ∧
    (∀ i j, 0 ≤ twoStateTransfer t i j) ∧
    (∀ i, ∑ j, twoStateTransfer t i j = 1) ∧
    (∀ i j, (1/2 : ℝ) * twoStateTransfer t i j = (1/2 : ℝ) * twoStateTransfer t j i) ∧
    (twoStateTransfer t).mulVec ![1,1] = ![1,1] ∧
    (twoStateTransfer t).mulVec ![1,-1] = t • ![1,-1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · let a := Real.sqrt (1/2)
    let b := Real.sqrt (t/2)
    let w : Fin 2 → Fin 2 → ℝ :=
      ![![a,a], ![b,-b]]
    apply gram_observer_weight_psd w
    have h₁ : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
    have h₂ : b^2 = t/2 := Real.sq_sqrt (by positivity)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [w, twoStateTransfer, Fin.sum_univ_two] <;> nlinarith only [h₁, h₂]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [twoStateTransfer] <;> linarith
  · intro i
    fin_cases i <;> norm_num [twoStateTransfer, Fin.sum_univ_two] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · funext i
    fin_cases i <;> norm_num [twoStateTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · funext i
    fin_cases i <;> norm_num [twoStateTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The constant mode is stationary and the full mean-zero subspace is the
contrast mode, with eigenvalue t. -/
theorem two_state_stationary_and_contrast_modes (t : ℝ) :
    (∀ j, ∑ i, (1/2 : ℝ) * twoStateTransfer t i j = 1/2) ∧
    (∀ f : Fin 2 → ℝ, ∑ i, f i = 0 → (twoStateTransfer t).mulVec f = t • f) := by
  constructor
  · intro j
    fin_cases j <;> norm_num [twoStateTransfer, Fin.sum_univ_two] <;> ring
  · intro f hf
    have hf' : f 1 = -(f 0) := by
      simp only [Fin.sum_univ_two] at hf
      linarith
    funext i
    fin_cases i <;>
      norm_num [twoStateTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hf'] <;> ring

theorem stationary_distribution_generator_nonuniqueness :
    let P₁ := twoStateTransfer (1/2)
    let P₂ := twoStateTransfer 0
    P₁ ≠ P₂ ∧
    (∀ t ∈ ({1/2, 0} : Finset ℝ), (twoStateTransfer t).PosSemidef ∧
      (∀ i j, 0 ≤ twoStateTransfer t i j) ∧
      (∀ i, ∑ j, twoStateTransfer t i j = 1) ∧
      (∀ i j, (1/2 : ℝ) * twoStateTransfer t i j = (1/2 : ℝ) * twoStateTransfer t j i) ∧
      (twoStateTransfer t).mulVec ![1,1] = ![1,1] ∧
      (twoStateTransfer t).mulVec ![1,-1] = t • ![1,-1]) ∧
    (1 : ℝ) - 1/2 < 1 - 0 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro h
    have h₀ := congrArg (fun P : Matrix (Fin 2) (Fin 2) ℝ => P 0 0) h
    norm_num [twoStateTransfer] at h₀
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact twoState_properties _ (by norm_num) (by norm_num)
    · exact twoState_properties _ (by norm_num) (by norm_num)

abbrev SystemRecord := Fin 2 × Fin 2

def enlargedTransfer : Matrix SystemRecord SystemRecord ℝ :=
  fun i j => if i.2 = j.2 then 1/2 else 0

def recordInput : Matrix (Fin 2) SystemRecord ℝ :=
  fun x i => if i = (x,x) then 1 else 0

def recordOutput (agreement : Bool) : Matrix SystemRecord (Fin 2) ℝ :=
  fun i x => if i.1 = x ∧ (agreement = true → i.2 = x) then 1 else 0

theorem enlarged_transfer_semigroup_exact (k l : ℕ) :
    enlargedTransfer ^ (k + l) = enlargedTransfer ^ k * enlargedTransfer ^ l :=
  pow_add _ _ _

theorem enlarged_transfer_psd : enlargedTransfer.PosSemidef := by
  apply gram_observer_weight_psd (A := SystemRecord)
    (fun a i => if a.2 = i.2 then 1/2 else 0)
  intro ⟨i,r⟩ ⟨j,s⟩
  fin_cases r <;> fin_cases s <;>
    norm_num [enlargedTransfer, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem enlarged_transfer_stochastic :
    (∀ i j, 0 ≤ enlargedTransfer i j) ∧ (∀ i, ∑ j, enlargedTransfer i j = 1) := by
  constructor
  · intro i j
    by_cases h : i.2 = j.2 <;> simp [enlargedTransfer, h]
  · intro ⟨i,r⟩
    fin_cases r <;> norm_num [enlargedTransfer, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem enlargedTransfer_sq : enlargedTransfer ^ 2 = enlargedTransfer := by
  ext ⟨i,r⟩ ⟨j,s⟩
  fin_cases r <;> fin_cases s <;>
    norm_num [enlargedTransfer, pow_two, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem enlarged_projection_recovers_non_markov_cuts :
    let T : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1/2
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1
    recordInput * enlargedTransfer ^ 1 * recordOutput false = hadamard T W₁ ∧
    recordInput * enlargedTransfer ^ 2 * recordOutput true = hadamard (T^2) 1 ∧
    recordInput * enlargedTransfer ^ 2 * recordOutput true =
      (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    recordInput * enlargedTransfer ^ 2 * recordOutput true ≠
      (recordInput * enlargedTransfer ^ 1 * recordOutput false)^2 := by
  dsimp only
  rw [pow_one, enlargedTransfer_sq]
  have h₁ : recordInput * enlargedTransfer * recordOutput false = fun _ _ => 1/2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [recordInput, enlargedTransfer, recordOutput, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  have h₂ : recordInput * enlargedTransfer * recordOutput true =
      (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [recordInput, enlargedTransfer, recordOutput, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
  rw [h₁, h₂]
  refine ⟨by ext i j; simp [hadamard], ?_, rfl, ?_⟩
  · ext i j
    norm_num [hadamard, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h₀ := congrArg (fun P : Matrix (Fin 2) (Fin 2) ℝ => P 0 1) h
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h₀

end

end TongWorld
