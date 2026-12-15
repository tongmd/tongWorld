import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! # Determinant growth with a fixed constant vector -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] [Zero I]

/-- Cramer's identity permits an exact replacement of column zero, even
when the original matrix is singular. -/
private theorem deformed_column (B : Matrix I I ℤ)
    (hB : B *ᵥ (fun _ => (1:ℤ)) = (fun _ => (1:ℤ))) :
    (B.updateCol 0 (fun _ => (1:ℤ))).det = B.det := by
  let e : I → ℤ := fun _ => 1
  have h : B *ᵥ e = e := hB
  change (B.updateCol 0 e).det = _
  rw [← cramer_apply,cramer_eq_adjugate_mulVec,← h,mulVec_mulVec,adjugate_mul,
    smul_mulVec_assoc,one_mulVec,Pi.smul_apply,smul_eq_mul]
  exact mul_one _

/-- The constant column contributes a factor of one in every permutation
term, leaving only |I|−1 entries that can grow with t. -/
theorem deformed_det (A : Matrix I I ℤ) (hz : A *ᵥ (fun _ => (1:ℤ)) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t →
      (((1 + (t:ℤ) • A).det.natAbs:ℕ):ℝ) ≤ C*(t:ℝ)^(Fintype.card I - 1) := by
  let J := Finset.univ.erase (0:I)
  let f (σ : Equiv.Perm I) (j : I) : ℝ := 1 + |(A (σ j) j:ℝ)|
  refine ⟨∑ σ : Equiv.Perm I, ∏ j ∈ J, f σ j,?_,fun t ht => ?_⟩
  · exact Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => by unfold f; positivity)
      Finset.univ_nonempty
  let B := 1 + (t:ℤ) • A
  have hB : B *ᵥ (fun _ => (1:ℤ)) = (fun _ => (1:ℤ)) := by
    rw [show B = 1 + (t:ℤ) • A from rfl,add_mulVec,one_mulVec,smul_mulVec_assoc,hz,
      smul_zero,add_zero]
  have hb (σ : Equiv.Perm I) (j : I) : |(B (σ j) j:ℝ)| ≤ f σ j*t := by
    have hone : |((1 : Matrix I I ℤ) (σ j) j:ℝ)| ≤ (t:ℝ) := by
      refine le_trans ?_ (by exact_mod_cast ht : (1:ℝ) ≤ t)
      rw [Matrix.one_apply]
      split <;> simp
    simp only [B,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,
      Int.cast_natCast]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℝ)),mul_comm (t:ℝ)]
    unfold f
    rw [add_mul,one_mul]
    exact add_le_add hone le_rfl
  let F := (Int.castRingHom ℝ).mapMatrix (B.updateCol 0 (fun _ => (1:ℤ)))
  have hdet : F.det = (B.det:ℝ) := by
    unfold F
    rw [← RingHom.map_det,deformed_column B hB]
    rfl
  change (B.det.natAbs:ℝ) ≤ _
  rw [Nat.cast_natAbs,Int.cast_abs,← hdet,Matrix.det_apply',Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0:I))]
  have h0 : F (σ 0) 0 = 1 := by
    change (((B.updateCol 0 (fun _ => (1:ℤ))) (σ 0) 0:ℤ):ℝ) = 1
    simp
  rw [h0,abs_one,mul_one]
  calc
    _ ≤ ∏ j ∈ J, f σ j * t := by
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j hj => ?_)
      change |(((B.updateCol 0 (fun _ => (1:ℤ))) (σ j) j:ℤ):ℝ)| ≤ _
      rw [Matrix.updateCol_apply,if_neg (Finset.mem_erase.mp hj).1]
      exact hb σ j
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      simp only [J,Finset.card_erase_of_mem (Finset.mem_univ (0:I)),Finset.card_univ]

end TongWorld.ArithmeticCuts
