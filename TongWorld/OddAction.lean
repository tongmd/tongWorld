import TongWorld.OddInverse
import TongWorld.SevenCompanion

/-! # Polynomial action on one-sided integer sequences -/

namespace TongWorld.ArithmeticCuts
open Polynomial

def oddShift : Module.End ℤ (ℕ → ℤ) where
  toFun x k := x (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def oddAct := aeval (R := ℤ) oddShift

private theorem shift_pow (n : ℕ) (x : ℕ → ℤ) (k : ℕ) :
    (oddShift^n) x k = x (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (oddShift^n) x (k+1) = _
    rw [ih,Nat.add_right_comm, Nat.add_assoc]

theorem odd_act_quad (a : ℤ) (x : ℕ → ℤ) (k : ℕ) :
    oddAct (oddQuad a) x k = seqQuad a x k := by
  simp only [oddAct,oddQuad,map_add,map_sub,map_pow,aeval_X,map_mul,aeval_C,map_one,
    LinearMap.add_apply,LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply,
    Module.algebraMap_end_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,shift_pow]
  rfl

theorem odd_act_cube (c : ℤ) (x : ℕ → ℤ) (k : ℕ) :
    oddAct ((X-1)*oddQuad c) x k = seqCube c x k := by
  rw [map_mul,Module.End.mul_apply,map_sub,map_one,LinearMap.sub_apply,Pi.sub_apply,
    Module.End.one_apply,odd_act_quad]
  rw [show oddAct X = oddShift from aeval_X _]
  change oddAct (oddQuad c) x (k+1) - _ = _
  rw [odd_act_quad]
  simp only [seqQuad,seqCube,Nat.add_assoc,Nat.reduceAdd]
  ring

/-- A monic polynomial reducing to the period polynomial annihilates
the spike modulo the same modulus. -/
theorem odd_act_spike {m n : ℕ} [NeZero n] (P : ℤ[X])
    (hP : P.map (Int.castRingHom (ZMod m)) = X^n-1) (k : ℕ) :
    (m:ℤ) ∣ oddAct P (cycleSpike n) k := by
  have hd : C (m:ℤ) ∣ P - (X^n - 1) := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod m) _ = 0
    rw [← coeff_map,Polynomial.map_sub,hP,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_one,sub_self,coeff_zero]
  obtain ⟨R,hR⟩ := hd
  rw [sub_eq_iff_eq_add.mp hR,map_add,LinearMap.add_apply,Pi.add_apply,map_sub,
    LinearMap.sub_apply,Pi.sub_apply,map_one,Module.End.one_apply,map_pow,map_mul,
    Module.End.mul_apply]
  change ((m:ℤ) ∣ (aeval oddShift (C (m:ℤ))) _ k +
    (((aeval (R := ℤ) oddShift X)^n) (cycleSpike n) k - cycleSpike n k))
  rw [aeval_C,Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul,aeval_X,shift_pow]
  simp only [cycleSpike,Nat.cast_add,ZMod.natCast_self,add_zero,sub_self]
  exact dvd_mul_right _ _

end TongWorld.ArithmeticCuts
