import TongWorld.KoszulTable
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! # Rank cost of two products in the three-slice Koszul minor -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {l : ℕ}

private def koszulBlock : KoszulIndex l → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

private def koszulSlot : KoszulIndex l → Fin (l+1) :=
  Sum.elim id (Sum.elim id (koszulEnd l))

private noncomputable def koszulSkew (a : Fin (l+2) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, a 1, -a 2; -a 1, 0, a 0; a 2, -a 0, 0]

private theorem koszul_skew_rank (a : Fin (l+2) → ℝ) : (koszulSkew a).rank ≤ 2 := by
  have hd : (koszulSkew a).det = 0 := by
    simp [det_fin_three, koszulSkew]
    ring
  by_contra! h
  have hu : IsUnit (koszulSkew a) := by
    apply mulVec_surjective_iff_isUnit.mp
    change Function.Surjective (koszulSkew a).mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    change (koszulSkew a).rank = 3
    have := (koszulSkew a).rank_le_width
    omega
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)) hd

private noncomputable def koszulTerm (a b c : Fin (l+2) → ℝ) :
    Matrix (KoszulIndex l) (KoszulIndex l) ℝ :=
  Matrix.of fun i j => koszulSkew a (koszulBlock i) (koszulBlock j) *
    b (koszulSlot i).castSucc * c (koszulSlot j).rev.castSucc

private theorem koszul_term_rank (a b c : Fin (l+2) → ℝ) :
    (koszulTerm a b c).rank ≤ 2 := by
  let L : Matrix (KoszulIndex l) (Fin 3) ℝ :=
    Matrix.of fun i r => if r = koszulBlock i then b (koszulSlot i).castSucc else 0
  let U : Matrix (Fin 3) (KoszulIndex l) ℝ :=
    Matrix.of fun r j => if r = koszulBlock j then c (koszulSlot j).rev.castSucc else 0
  have h : koszulTerm a b c = L * koszulSkew a * U := by
    ext i j
    simp [L, U, koszulTerm, Matrix.mul_apply, mul_ite, ite_mul, mul_comm]
  rw [h]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (koszul_skew_rank a))

private theorem koszul_rank_add {I : Type*} [Fintype I] (B D : Matrix I I ℝ) :
    (B + D).rank ≤ B.rank + D.rank := by
  simp only [Matrix.rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨B.row i, Submodule.subset_span ⟨i,rfl⟩,
    D.row i, Submodule.subset_span ⟨i,rfl⟩, rfl⟩

/-- Each product contributes at most the rank of one alternating three-by-three matrix. -/
theorem koszul_rank (a b c : Fin 2 → Fin (l+2) → ℝ)
    (A : Fin (l+2) → Fin (l+2) → Fin (l+2) → ℝ)
    (ha : ∀ i j k, A i j k = ∑ r, a r i * b r j * c r k) :
    (koszulTable A).rank ≤ 4 := by
  have h : koszulTable A = koszulTerm (a 0) (b 0) (c 0) + koszulTerm (a 1) (b 1) (c 1) := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [koszulTable, koszulMinor, koszulSlice, koszulTerm, koszulSkew, koszulBlock, koszulSlot,
        ha, Fin.sum_univ_two, neg_add] <;> exact add_comm _ _
  rw [h]
  exact (koszul_rank_add _ _).trans (add_le_add (koszul_term_rank _ _ _) (koszul_term_rank _ _ _))

end TongWorld.ArithmeticCuts
