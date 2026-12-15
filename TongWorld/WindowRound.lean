import TongWorld.OddAction
import Mathlib.Algebra.Polynomial.ofFn

/-! # Rounding a scaled polynomial inverse on an integral grid -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- Divide each coefficient by the grid spacing, using nonnegative
remainders. The degree bound survives even when all remainders vanish. -/
theorem window_round {K D b L : ℕ} (hk : 0 < K) (hb : 0 < b) (U : ℤ[X])
    (hu : U.natDegree < L) :
    ∃ W E : ℤ[X], E = C (D:ℤ)*U - C ((K:ℤ)*b)*W ∧ E.natDegree < L ∧
      ∀ i < L, |E.coeff i| ≤ (K:ℤ)*b := by
  let M := (K:ℤ)*b
  let f (i : Fin L) := (D:ℤ)*U.coeff i.val
  have hM : 0 < M := Int.mul_pos (by exact_mod_cast hk) (by exact_mod_cast hb)
  refine ⟨ofFn L (fun i => f i / M), ofFn L (fun i => f i % M), ?_,
    ofFn_natDegree_lt (by omega) _, ?_⟩
  · ext i
    rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases hi : i < L
    · rw [ofFn_coeff_eq_val_of_lt _ hi, ofFn_coeff_eq_val_of_lt _ hi]
      exact Int.emod_def _ _
    · rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),
        ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),
        coeff_eq_zero_of_natDegree_lt (hu.trans_le (le_of_not_gt hi)),mul_zero,mul_zero,sub_zero]
  · intro i hi
    rw [ofFn_coeff_eq_val_of_lt _ hi,abs_of_nonneg (Int.emod_nonneg _ hM.ne')]
    exact (Int.emod_lt_of_pos _ hM).le

/-- On a sequence annihilated by P, the unrounded inverse acts by b.
After rounding, the discrepancy is the action of the remainder. -/
theorem window_identity {K D b : ℕ} (P Y U V W E : ℤ[X])
    (h : Y*U = C (b:ℤ) + P*V)
    (he : E = C (D:ℤ)*U - C ((K:ℤ)*b)*W)
    (z : ℕ → ℤ) (hz : oddAct P z = 0) (k : ℕ) :
    (b:ℤ) * ((D:ℤ) * z k - (K:ℤ) * oddAct W (oddAct Y z) k) =
      oddAct E (oddAct Y z) k := by
  have hu : oddAct U (oddAct Y z) = (b:ℤ) • z := by
    rw [← Module.End.mul_apply,← map_mul,mul_comm,h,map_add,LinearMap.add_apply,
      mul_comm P V,map_mul,Module.End.mul_apply,hz,map_zero,add_zero,
      show oddAct (C (b:ℤ)) = _ from aeval_C oddShift _,Module.algebraMap_end_apply]
  rw [he,map_sub,LinearMap.sub_apply,Pi.sub_apply,map_mul,map_mul,Module.End.mul_apply,
    Module.End.mul_apply,hu,show oddAct (C (D:ℤ)) = _ from aeval_C oddShift _,
    show oddAct (C ((K:ℤ)*b)) = _ from aeval_C oddShift _]
  simp only [Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul]
  ring

end TongWorld.ArithmeticCuts
