import TongWorld.AxesTable
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! # Rank cost of any product sum in the three-slice Koszul minor -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {l t R : ℕ}

private noncomputable def axesSkew (a : AxesModes l t → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, a (.inl 1), -a (.inl 2); -a (.inl 1), 0, a (.inl 0); a (.inl 2), -a (.inl 0), 0]

private theorem axes_skew_rank (a : AxesModes l t → ℝ) : (axesSkew a).rank ≤ 2 := by
  have hd : (axesSkew a).det = 0 := by
    simp [det_fin_three, axesSkew]
    ring
  by_contra! h
  have hu : IsUnit (axesSkew a) := by
    apply mulVec_surjective_iff_isUnit.mp
    change Function.Surjective (axesSkew a).mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    change (axesSkew a).rank = 3
    have := (axesSkew a).rank_le_width
    omega
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)) hd

private noncomputable def axesTerm (a b c : AxesModes l t → ℝ) :
    Matrix (AxesIndex l t) (AxesIndex l t) ℝ :=
  Matrix.of fun i j => axesSkew a (axesBlock i) (axesBlock j) *
    b (axesSlot i) * c (axesSlot j)

private theorem axes_term_rank (a b c : AxesModes l t → ℝ) :
    (axesTerm a b c).rank ≤ 2 := by
  let L : Matrix (AxesIndex l t) (Fin 3) ℝ :=
    Matrix.of fun i r => if r = axesBlock i then b (axesSlot i) else 0
  let U : Matrix (Fin 3) (AxesIndex l t) ℝ :=
    Matrix.of fun r j => if r = axesBlock j then c (axesSlot j) else 0
  have h : axesTerm a b c = L * axesSkew a * U := by
    ext i j
    simp [L, U, axesTerm, Matrix.mul_apply, mul_ite, ite_mul, mul_comm]
  rw [h]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (axes_skew_rank a))

private theorem axes_rank_add {I : Type*} [Fintype I] (B D : Matrix I I ℝ) :
    (B + D).rank ≤ B.rank + D.rank := by
  simp only [Matrix.rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨B.row i, Submodule.subset_span ⟨i,rfl⟩,
    D.row i, Submodule.subset_span ⟨i,rfl⟩, rfl⟩

/-- An arbitrary sum of R real products costs at most two ranks per
product, independently of the chosen endpoint block size. -/
theorem axes_rank (a b c : Fin R → AxesModes l t → ℝ)
    (A : AxesModes l t → AxesModes l t → AxesModes l t → ℝ)
    (ha : ∀ i j k, A i j k = ∑ r, a r i * b r j * c r k) :
    (axesTable A).rank ≤ 2*R := by
  have he : axesTable A = ∑ r, axesTerm (a r) (b r) (c r) := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [axesTable, axesMinor, axesTerm, axesSkew, axesBlock, axesSlot,
        ha, Matrix.sum_apply, Finset.sum_neg_distrib]
  have hs (S : Finset (Fin R)) :
      (∑ r ∈ S, axesTerm (a r) (b r) (c r)).rank ≤ 2*S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi]
      apply (axes_rank_add _ _).trans
      exact (add_le_add (axes_term_rank _ _ _) ih).trans_eq (by ring)
  rw [he]
  simpa using hs Finset.univ

end TongWorld.ArithmeticCuts
