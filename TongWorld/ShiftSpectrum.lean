import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # A real eigenbasis for a weighted cyclic shift with an integral diagonal -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {n : ℕ} [NeZero n]

/-- The full product closes the recurrence at the last coordinate. -/
private theorem shift_step (f : ZMod n → ℝ) (z : ℤ) (h : ∏ i, f i = (z : ℝ)) (i : ZMod n) :
    (if i+1=0 then (z : ℝ) else 1) * (∏ a ∈ Finset.range (i+1).val, f (a : ZMod n)) =
      (∏ a ∈ Finset.range i.val, f (a : ZMod n)) * f i := by
  have hc : ((i.val+1 : ℕ) : ZMod n) = i+1 := by rw [Nat.cast_add,Nat.cast_one,i.natCast_zmod_val]
  have hv : (i+1).val = (i.val+1) % n := by rw [← hc,ZMod.val_natCast]
  have hp := Finset.prod_range_succ (fun a : ℕ => f (a : ZMod n)) i.val
  rw [ZMod.natCast_zmod_val] at hp
  rw [hv,← hp]
  rcases (show i.val + 1 ≤ n from i.val_lt).lt_or_eq with hl | he
  · have hne : i+1 ≠ 0 := by
      intro hz
      rw [hz,ZMod.val_zero,Nat.mod_eq_of_lt hl] at hv
      exact Nat.succ_ne_zero _ hv.symm
    rw [if_neg hne,one_mul,Nat.mod_eq_of_lt hl]
  · let e : Fin n ≃ ZMod n :=
      { toFun := fun j => (j.val : ZMod n)
        invFun := fun j => ⟨j.val,j.val_lt⟩
        left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
        right_inv := fun j => ZMod.natCast_zmod_val j }
    have hz : i+1=0 := by rw [← hc,he,ZMod.natCast_self]
    rw [if_pos hz,he,Nat.mod_self,Finset.range_zero,Finset.prod_empty,mul_one,
      ← Fin.prod_univ_eq_prod_range]
    exact h.symm.trans (e.prod_comp f).symm

/-- The powers of a weighted cyclic shift plus a diagonal have a common expansion
in real rank-one matrices when the product equation has distinct real roots. -/
theorem shift_spectrum (d : ZMod n → ℤ) (z : ℤ) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hp : ∀ j, ∏ i : ZMod n, (x j - (d i : ℝ)) = (z : ℝ)) :
    ∃ b c : Fin n → ZMod n → ℝ, ∀ (k : ℕ) (i j : ZMod n),
      (((Matrix.of (fun i j : ZMod n => (if i+1=j then (if j=0 then z else 1) else 0) +
        (if i=j then d i else 0))) ^ k) i j : ℝ) =
        ∑ l : Fin n, x l ^ k * b l i * c l j := by
  let A := Matrix.of fun i j : ZMod n =>
    (if i+1=j then (if j=0 then z else 1) else 0) + (if i=j then d i else 0)
  let M := (Int.castRingHom ℝ).mapMatrix A
  let b (l : Fin n) (i : ZMod n) := ∏ a ∈ Finset.range i.val, (x l - (d (a : ZMod n) : ℝ))
  have he (l : Fin n) : Module.End.HasEigenvector (Matrix.toLinAlgEquiv' M) (x l) (b l) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
    · ext i
      have hs : (if i+1=0 then (z : ℝ) else 1) * b l (i+1) =
          b l i * (x l - d i) := shift_step _ z (hp l) i
      change (∑ j, (A i j : ℝ) * b l j) = x l * b l i
      simp only [A,Matrix.of_apply,Int.cast_add,apply_ite Int.cast,Int.cast_one,Int.cast_zero,
        add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
        Finset.mem_univ,if_true]
      rw [ite_mul,one_mul] at hs
      rw [hs,mul_sub,mul_comm (b l i) (d i : ℝ),sub_add_cancel,mul_comm]
    · intro hzero
      have h := congrFun hzero 0
      simp [b] at h
  have hli := Module.End.eigenvectors_linearIndependent' _ x hx b he
  have hn : Fintype.card (Fin n) = Module.finrank ℝ (ZMod n → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card,ZMod.card,Fintype.card_fin]
  let B := basisOfLinearIndependentOfCardEqFinrank hli hn
  have hb : ⇑B = b := coe_basisOfLinearIndependentOfCardEqFinrank hli hn
  refine ⟨b,fun l j => B.repr (Pi.single j 1) l,fun k i j => ?_⟩
  have h := congrArg (fun v => (Matrix.toLinAlgEquiv' M ^ k) v)
    (B.sum_repr (Pi.single j 1))
  simp only [map_sum,map_smul,hb,Module.End.HasEigenvector.pow_apply (he _)] at h
  rw [← map_pow,Matrix.toLinAlgEquiv'_apply,Matrix.mulVec_single_one] at h
  change ((Int.castRingHom ℝ).mapMatrix (A ^ k)) i j = _
  rw [map_pow]
  have hi := congrFun h.symm i
  simp only [Matrix.transpose_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hi
  exact hi.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

end TongWorld.ArithmeticCuts
