import TongWorld.PolyDetect

/-! # Extracting the first coefficient of a polynomial family -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Polynomial Finset

variable {n m : ℕ} {R : Type*} [CommRing R]

private theorem move (f : Fin n → Fin n → Fin n → Fin n → R) :
    (∑ i, ∑ j, ∑ k, ∑ a, f i j k a) = ∑ a, ∑ i, ∑ j, ∑ k, f i j k a := by
  rw [sum_comm (f:=fun a i => ∑ j, ∑ k, f i j k a)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f:=fun a j => ∑ k, f i j k a)]
  exact sum_congr rfl fun _ _ => sum_comm

def composeRows (A B : Rows n R) : Rows n R := fun i j => ∑ r, A i r * B r j

theorem mix_mix (T : Table n R) (U V W A B D : Rows n R) :
    mix (mix T U V W) A B D =
      mix T (composeRows A U) (composeRows B V) (composeRows D W) := by
  funext i j k
  simp only [mix,composeRows,mul_sum,sum_mul]
  rw [move]
  refine sum_congr rfl fun a _ => ?_
  rw [move]
  refine sum_congr rfl fun b _ => ?_
  rw [move]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  conv_lhs => arg 2; ext s; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

private theorem mix_scale (z : R) (T : Table n R) (A B D : Rows n R) :
    mix (z • T) A B D = z • mix T A B D := by
  funext i j k
  simp only [mix,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  ring

private theorem test_scale (z : R) (T : Table n R) (s : Fin 3 → Fin n) (u v : Arm n m) :
    test s (z • T) u v = z • test s T u v := by
  ext i j
  simp only [test,cut,of_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> simp

variable {K : Type*} [Field K] {T : Table n K} {W : Table n K[X]}

/-- A common power of X may be removed before specializing at zero. -/
theorem poly_of_initial {U V D : Rows n K[X]} {d : ℕ}
    (he : mix (change C T) U V D = (X^d : K[X]) • W)
    (ht : Detected m (change (evalRingHom 0) W)) : PolyDetected m T := by
  obtain ⟨A,B,F,s,u,v,h⟩ := ht
  refine ⟨composeRows (push C A) U,composeRows (push C B) V,
    composeRows (push C F) D,s,u,v,?_⟩
  rw [←mix_mix,he,mix_scale,test_scale,Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) ?_
  intro hz
  have hzero := congrArg (evalRingHom (0:K)) hz
  rw [map_test,change_mix,map_zero] at hzero
  have ha (L : Rows n K) : push (evalRingHom 0) (push C L) = L := by
    funext i j
    simp [push]
  rw [ha,ha,ha] at hzero
  exact h hzero

end TongWorld.ArithmeticCuts.TriCut
