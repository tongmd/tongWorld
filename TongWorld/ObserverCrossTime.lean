import TongWorld.ObserverReflectionPositivity
import Mathlib.Analysis.Matrix
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-! # Two positive observer cuts with an exact composition defect -/

namespace TongWorld
open Matrix

noncomputable section
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

private theorem uniform_minimum (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : ∀ i j, A i j = 1 / 2) : IsLeast (spectrum ℝ A) 0 := by
  constructor
  · rw [spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      not_ne_iff, Matrix.det_fin_two]
    norm_num [ha]
  · intro x hx
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
      Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two] at hx
    norm_num [Matrix.one_apply,ha] at hx
    nlinarith [sq_nonneg x]

private theorem defect_norm :
    ‖(!![0,-1/2; -1/2,0] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 / Real.sqrt 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Fin.sum_univ_two]
  norm_num [Real.norm_eq_abs]

/-- The cuts use the raw transfer weights. At one step every endpoint
is accepted. At two steps only paths with equal endpoints are retained. -/
theorem two_state_cross_time_obstruction :
    let T : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M₁ := hadamard T W₁
    let M₂ := hadamard (T ^ 2) W₂
    T.PosSemidef ∧ (∀ i j, 0 ≤ T i j) ∧ (∀ i, ∑ j, T i j = 1) ∧
    W₁.PosSemidef ∧ W₂.PosSemidef ∧
    (∀ i j, W₁ i j = 1 ∧ W₂ i j = if i = j then 1 else 0) ∧
    M₁ = T ∧ M₂ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ i, ∑ j, M₂ i j = 1 / 2) ∧
    M₁.PosSemidef ∧ M₂.PosSemidef ∧
    IsLeast (spectrum ℝ M₁) 0 ∧ IsLeast (spectrum ℝ M₂) (1 / 2) ∧
    M₁ ^ 2 = T ∧ M₂ ≠ M₁ ^ 2 ∧
    M₂ - M₁ ^ 2 = !![0,-1/2; -1/2,0] ∧ ‖M₂ - M₁ ^ 2‖ = 1 / Real.sqrt 2 := by
  intro T W₁ W₂ M₁ M₂
  have hT : T.PosSemidef := by
    apply gram_observer_weight_psd (A := Fin 2) (fun _ _ => 1/2)
    intro i j
    norm_num [T, Fin.sum_univ_two]
  have hW : W₁.PosSemidef := by
    apply gram_observer_weight_psd (A := Unit) (fun _ _ => 1)
    intro i j
    simp [W₁]
  have hW' : W₂.PosSemidef := PosSemidef.one
  have hsq : T ^ 2 = T := by
    ext i j
    norm_num [T,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  have h₁ : M₁ = T := by
    ext i j
    simp [M₁,hadamard,W₁]
  have h₂ : M₂ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    unfold M₂
    rw [hsq]
    rfl
  have hdef : M₂ - M₁ ^ 2 = !![0,-1/2; -1/2,0] := by
    rw [h₂,h₁,hsq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T,Matrix.one_apply]
  refine ⟨hT,fun _ _ => by norm_num [T],fun i => by norm_num [T,Fin.sum_univ_two],
    hW,hW',fun i j => ⟨rfl,Matrix.one_apply⟩,h₁,h₂,?_,
    psd_weight_preserves_reflection_positivity hT hW,
    psd_weight_preserves_reflection_positivity (hT.pow 2) hW',?_,?_,
    by rw [h₁,hsq],?_,hdef,by rw [hdef,defect_norm]⟩
  · intro i
    rw [h₂]
    simp [Matrix.one_apply]
  · rw [h₁]
    exact uniform_minimum T (fun _ _ => rfl)
  · rw [h₂,← Algebra.algebraMap_eq_smul_one,spectrum.scalar_eq]
    exact isLeast_singleton
  · intro he
    rw [he,sub_self] at hdef
    have hx := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hdef
    norm_num at hx

end
end TongWorld
