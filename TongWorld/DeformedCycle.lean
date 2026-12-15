import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Commuting lifts of a cycle with prescribed total weight -/

namespace TongWorld.ArithmeticCuts
open Matrix

/-- Add h to the transition from the last coordinate to zero, subtract
h from the transition to one, and give zero the extra left weight h.
The powers of this single matrix lift all cyclic translations. -/
theorem deformed_cycle {n h M : ℕ} [NeZero n] (hM : M ∣ h) (hone : n = 1 → h = 0) :
    ∃ (R : ZMod n → Matrix (ZMod n) (ZMod n) ℤ) (l : ZMod n → ℤ) (z : ZMod n),
      l z = 1 ∧ (∑ i, l i) = ((n+h:ℕ):ℤ) ∧
      (∀ i j, R i * R j = R j * R i) ∧
      (∀ i, R i *ᵥ (fun _ => (1:ℤ)) = (fun _ => (1:ℤ))) ∧
      (∀ i, l ᵥ* R i = l) ∧
      (∀ i j k, (R i j k:ZMod M) = if j+i=k then 1 else 0) := by
  let l (j : ZMod n) : ℤ := 1 + if j = 0 then (h:ℤ) else 0
  let B : Matrix (ZMod n) (ZMod n) ℤ := Matrix.of fun j k =>
    (if j+1=k then 1 else 0) +
      if j = -1 then (h:ℤ)*((if k=0 then 1 else 0) - (if k=1 then 1 else 0)) else 0
  have hl : l (-1) = 1 := by
    by_cases hn : n = 1
    · simp [l,hone hn]
    · have hpos := NeZero.ne n
      haveI : Fact (1 < n) := ⟨by omega⟩
      simp [l]
  have hleft : l ᵥ* B = l := by
    funext k
    have hcol : (l ᵥ* B) k = l (k-1) +
        l (-1)*((h:ℤ)*((if k=0 then 1 else 0) - (if k=1 then 1 else 0))) := by
      simp [vecMul,dotProduct,B,mul_add,Finset.sum_add_distrib,mul_ite,← eq_sub_iff_add_eq]
    rw [hcol,hl]
    simp only [l,sub_eq_zero]
    split_ifs <;> ring
  have hright : B *ᵥ (fun _ => (1:ℤ)) = (fun _ => (1:ℤ)) := by
    funext j
    by_cases hj : j = -1
    · simp [mulVec,dotProduct,B,hj,Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_sub_distrib]
    · simp [mulVec,dotProduct,B,hj]
  have hb (j k : ZMod n) : (B j k:ZMod M) = if j+1=k then 1 else 0 := by
    have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd h M).mpr hM
    simp [B,hz]
  have hpow (a : ℕ) (j k : ZMod n) :
      ((B^a) j k:ZMod M) = if j+(a:ZMod n)=k then 1 else 0 := by
    induction a generalizing j with
    | zero => simp [Matrix.one_apply]
    | succ a ih =>
      rw [pow_succ',Matrix.mul_apply]
      simp only [Int.cast_sum,Int.cast_mul,hb,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rw [ih,Nat.cast_succ,add_assoc,add_comm (1:ZMod n)]
  refine ⟨fun i => B^i.val,l,-1,hl,?_,?_,?_,?_,?_⟩
  · simp [l,Finset.sum_add_distrib,ZMod.card]
  · intro i j
    exact (Commute.refl B).pow_pow _ _
  · intro i
    dsimp only
    induction i.val with
    | zero => rw [pow_zero,one_mulVec]
    | succ a ih => rw [pow_succ',← mulVec_mulVec,ih,hright]
  · intro i
    dsimp only
    induction i.val with
    | zero => rw [pow_zero,vecMul_one]
    | succ a ih => rw [pow_succ,← vecMul_vecMul,ih,hleft]
  · intro i j k
    rw [hpow,ZMod.natCast_zmod_val]

end TongWorld.ArithmeticCuts
