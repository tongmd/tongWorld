import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-! # Powers of a weighted cyclic shift modulo a diagonal correction -/

namespace TongWorld.ArithmeticCuts

variable {n m : ℕ} [NeZero n]

/-- A path of fewer than n steps crosses zero at most once. -/
private theorem shift_path (A : Matrix (ZMod n) (ZMod n) ℤ) (z : ℤ)
    (hA : ∀ i j, (A i j : ZMod m) = if i+1=j then (if j=0 then (z : ZMod m) else 1) else 0)
    (y : ZMod n) (a : ℕ) (ha : a < n) (k : ZMod n) :
    ((A ^ a) y k : ZMod m) =
      if (a : ZMod n)+y=k then (if n ≤ a+y.val then (z : ZMod m) else 1) else 0 := by
  have hy := y.val_lt
  induction a generalizing k with
  | zero =>
    simp only [pow_zero,Matrix.one_apply,apply_ite Int.cast,Int.cast_one,Int.cast_zero,
      Nat.cast_zero,zero_add,if_neg (not_le.mpr hy)]
  | succ a ih =>
    have hz : (a : ZMod n)+y+1=0 ↔ a+1+y.val=n := by
      have hc : ((a+1+y.val : ℕ) : ZMod n) = (a : ZMod n)+y+1 := by
        rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,add_right_comm]
      rw [← hc,ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun h => Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega),
        fun h => by rw [h]⟩
    rw [pow_succ,Matrix.mul_apply]
    simp only [Int.cast_sum,Int.cast_mul,ih (by omega),hA,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,Nat.cast_succ,add_right_comm (a : ZMod n) 1 y]
    by_cases hk : (a : ZMod n)+y+1=k
    · subst k
      simp only [if_true,hz]
      split_ifs <;> first | omega | simp
    · simp [hk]

/-- The reduced power contributes the weight z exactly on paths with a carry. -/
theorem shift_wrap (d : ZMod n → ℤ) (z : ℤ) (hd : ∀ i, (m:ℤ) ∣ d i) (x y k : ZMod n) :
    (m:ℤ) ∣ ((Matrix.of (fun i j : ZMod n => (if i+1=j then (if j=0 then z else 1) else 0) +
      (if i=j then d i else 0))) ^ x.val) y k -
      (if x+y=k then (if n ≤ x.val+y.val then z else 1) else 0) := by
  let A := Matrix.of fun i j : ZMod n =>
    (if i+1=j then (if j=0 then z else 1) else 0) + (if i=j then d i else 0)
  have hA (i j) : (A i j : ZMod m) =
      if i+1=j then (if j=0 then (z : ZMod m) else 1) else 0 := by
    simp only [A,Matrix.of_apply,Int.cast_add,apply_ite Int.cast,Int.cast_one,Int.cast_zero,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (hd i),ite_self,add_zero]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  simpa only [ZMod.natCast_zmod_val,apply_ite Int.cast,Int.cast_one,Int.cast_zero] using
    shift_path A z hA y x.val x.val_lt k

end TongWorld.ArithmeticCuts
