import TongWorld.MixedRule
import TongWorld.TriRank

/-! # Each product contributes rank at most two to the mixed skew matrix -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix
variable {K : Type*} [Field K] {n m R : ℕ}

private def strand (x y z : Fin n → K) (i : Slot n) : K :=
  if i.1=0 then x i.2 else if i.1=1 then y i.2 else z i.2

private def core (s : Fin 3 → Fin n) (x y z : Fin n → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    let q := if i+j=0 then x (s 0) else if i+j=1 then z (s 2) else y (s 1)
    if i=j then 0 else if i<j then q else -q

private theorem core_rank (s : Fin 3 → Fin n) (x y z : Fin n → K) :
    (core s x y z).rank ≤ 2 := by
  have hd : (core s x y z).det = 0 := by
    rw [det_fin_three]
    simp [core,show (0:Fin 3)<1 by decide,show (1:Fin 3)<2 by decide,
      show (0:Fin 3)<2 by decide,show ¬(2:Fin 3)<1 by decide,
      show (0:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide,
      show (2:Fin 3) ≠ 0 by decide,show (1:Fin 3)+(2:Fin 3) = 2+1 by decide]
    ring
  by_contra! h
  have hu : IsUnit (core s x y z) := by
    apply mulVec_surjective_iff_isUnit.mp
    change Function.Surjective (core s x y z).mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,Fintype.card_fin]
    change (core s x y z).rank = 3
    have := (core s x y z).rank_le_width
    omega
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)) hd

private theorem mixed_factor (s : Fin 3 → Fin n) (a b c : Fin n → K) (x y : Slot n) :
    mixedCut s (fun i j k => a i*b j*c k) x y =
      strand a b c x * core s a b c x.1 y.1 * strand a b c y := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  fin_cases i <;> fin_cases j <;>
    simp +decide [mixedCut,mixedCoord,strand,core] <;> ring_nf
  simp

private theorem mixed_term_rank (s : Fin 3 → Fin n) (u v : Arm n m) (a b c : Fin n → K) :
    (mixedTest s (fun i j k => a i*b j*c k) u v).rank ≤ 2 := by
  let r : Fin m ⊕ Fin m → Slot n := Sum.elim (fun i => (u i).1) (fun i => (v i).2)
  let t : Fin m ⊕ Fin m → Slot n := Sum.elim (fun i => (u i).2) (fun i => (v i).1)
  let L := Matrix.of fun i j => if j = (r i).1 then strand a b c (r i) else 0
  let U := Matrix.of fun i j => if i = (t j).1 then strand a b c (t j) else 0
  have h : mixedTest s (fun i j k => a i*b j*c k) u v = L * core s a b c * U := by
    ext i j
    change mixedCut s (fun i j k => a i*b j*c k) (r i) (t j) = _
    simp [L,U,Matrix.mul_apply,mul_ite,ite_mul,mixed_factor]
  rw [h]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (core_rank _ _ _ _))

private theorem mixed_rank_add {I : Type*} [Fintype I] (B D : Matrix I I K) :
    (B + D).rank ≤ B.rank + D.rank := by
  simp only [Matrix.rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨B.row i,Submodule.subset_span ⟨i,rfl⟩,
    D.row i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩

theorem mixed_test_rank (s : Fin 3 → Fin n) (u v : Arm n m) (T : Table n K)
    (a b c : Fin R → Fin n → K) (h : ∀ i j k, T i j k = ∑ r, a r i*b r j*c r k) :
    (mixedTest s T u v).rank ≤ 2*R := by
  let M (r : Fin R) := mixedTest s (fun i j k => a r i*b r j*c r k) u v
  have he : mixedTest s T u v = ∑ r, M r := by
    ext i j
    simp only [mixedTest,of_apply,Matrix.sum_apply,M,mixedCut,h]
    split_ifs <;> simp [Finset.sum_neg_distrib]
  have hr (U : Finset (Fin R)) : (∑ r ∈ U, M r).rank ≤ 2*U.card := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi,mul_add,mul_one,add_comm (2*_)]
      exact (mixed_rank_add _ _).trans (add_le_add (mixed_term_rank _ _ _ _ _ _) ih)
  rw [he]
  simpa using hr Finset.univ

end TongWorld.ArithmeticCuts.TriCut
