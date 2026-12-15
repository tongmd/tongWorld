import TongWorld.TriCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Rank cost of a rectangular selection from a three-slice Koszul matrix -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {K : Type*} [Field K] {n m R : ℕ}

private def skew (s : Fin 3 → Fin n) (a : Fin n → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => if i=j then 0 else if i<j then a (pick s i j) else -a (pick s i j)

private theorem skew_rank (s : Fin 3 → Fin n) (a : Fin n → K) : (skew s a).rank ≤ 2 := by
  have hd : (skew s a).det = 0 := by
    rw [det_fin_three]
    simp [skew,pick,show (0:Fin 3)<1 by decide,show (1:Fin 3)<2 by decide,
      show (0:Fin 3)<2 by decide,show ¬(2:Fin 3)<1 by decide,
      show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide,
      show (2:Fin 3) ≠ 0 by decide,show (1:Fin 3)+(2:Fin 3) = 2+1 by decide]
    ring
  by_contra! h
  have hu : IsUnit (skew s a) := by
    apply mulVec_surjective_iff_isUnit.mp
    change Function.Surjective (skew s a).mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,Fintype.card_fin]
    change (skew s a).rank = 3
    have := (skew s a).rank_le_width
    omega
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)) hd

private theorem term_rank (s : Fin 3 → Fin n) (u v : Arm n m) (a b c : Fin n → K) :
    (test s (fun i j k => a i*b j*c k) u v).rank ≤ 2 := by
  let r : Fin m ⊕ Fin m → Slot n := Sum.elim (fun i => (u i).1) (fun i => (v i).2)
  let t : Fin m ⊕ Fin m → Slot n := Sum.elim (fun i => (u i).2) (fun i => (v i).1)
  let L := Matrix.of fun i j => if j = (r i).1 then b (r i).2 else 0
  let U := Matrix.of fun i j => if i = (t j).1 then c (t j).2 else 0
  have h : test s (fun i j k => a i*b j*c k) u v = L * skew s a * U := by
    ext i j
    change cut s (fun i j k => a i*b j*c k) (r i) (t j) = _
    simp [L,U,Matrix.mul_apply,mul_ite,ite_mul]
    simp only [cut,skew,of_apply]
    split_ifs <;> ring
  rw [h]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (skew_rank s a))

private theorem rank_add {I : Type*} [Fintype I] (B D : Matrix I I K) :
    (B + D).rank ≤ B.rank + D.rank := by
  simp only [Matrix.rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨B.row i,Submodule.subset_span ⟨i,rfl⟩,
    D.row i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩

theorem test_rank (s : Fin 3 → Fin n) (u v : Arm n m) (T : Table n K)
    (a b c : Fin R → Fin n → K) (h : ∀ i j k, T i j k = ∑ r, a r i*b r j*c r k) :
    (test s T u v).rank ≤ 2*R := by
  let M (r : Fin R) := test s (fun i j k => a r i*b r j*c r k) u v
  have he : test s T u v = ∑ r, M r := by
    ext i j
    simp only [test,of_apply,Matrix.sum_apply,M,cut,h]
    split_ifs <;> simp [Finset.sum_neg_distrib]
  have hr (U : Finset (Fin R)) : (∑ r ∈ U, M r).rank ≤ 2*U.card := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi,mul_add,mul_one,add_comm (2*_)]
      exact (rank_add _ _).trans (add_le_add (term_rank _ _ _ _ _ _) ih)
  rw [he]
  simpa using hr Finset.univ

end TongWorld.ArithmeticCuts.TriCut
