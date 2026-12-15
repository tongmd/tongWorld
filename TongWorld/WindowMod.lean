import TongWorld.WindowAction

/-! # Divisibility of shift operators and a fixed initial sequence -/

namespace TongWorld.ArithmeticCuts
open Polynomial

theorem window_multiple {m : ℕ} {A P : ℤ[X]}
    (h : P.map (Int.castRingHom (ZMod m)) ∣ A.map (Int.castRingHom (ZMod m)))
    (x : ℕ → ℤ) (hx : oddAct P x = 0) (k : ℕ) : (m:ℤ) ∣ oddAct A x k := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨V,hV⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod m))
    ZMod.intCast_surjective R
  have hd : C (m:ℤ) ∣ A - V*P := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod m) _ = 0
    rw [← coeff_map,Polynomial.map_sub,Polynomial.map_mul,hV,hR,mul_comm R,sub_self,coeff_zero]
  obtain ⟨B,hB⟩ := hd
  rw [sub_eq_iff_eq_add.mp hB,map_add,LinearMap.add_apply,map_mul,map_mul,
    Module.End.mul_apply,Module.End.mul_apply,hx,map_zero,add_zero,
    show oddAct (C (m:ℤ)) = _ from aeval_C oddShift _,
    Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _

theorem window_start {n m d : ℕ} [NeZero n] (P Q U V : ℤ[X]) (hp : P.Monic)
    (h : X^n - 1 ∣ (P*Q).map (Int.castRingHom (ZMod m)))
    (hu : Q*U = C (d:ℤ) + P*V) :
    ∃ z : ℕ → ℤ, oddAct P z = 0 ∧
      ∀ k, (↑(m*d:ℕ):ℤ) ∣ oddAct Q ((d:ℤ) • cycleSpike n - z) k := by
  have h0 : oddAct (X^n-1) (cycleSpike n) = 0 := by
    funext k
    simpa only [Nat.cast_zero,zero_dvd_iff,Pi.zero_apply] using odd_act_spike (m:=0) (n:=n) (X^n-1) (by simp) k
  have hr : ∀ k, (m:ℤ) ∣ oddAct P (oddAct Q (cycleSpike n)) k := by
    intro k
    rw [← Module.End.mul_apply,← map_mul]
    exact window_multiple (by simpa using h) _ h0 k
  obtain ⟨y,hy,hxy⟩ := window_exact hp _ hr
  have hyU (R : ℤ[X]) : oddAct (P*R) y = 0 := by
    rw [mul_comm,map_mul,Module.End.mul_apply,hy,map_zero]
  refine ⟨oddAct U y,?_,fun k => ?_⟩
  · rw [← Module.End.mul_apply,← map_mul,hyU]
  rw [map_sub,map_smul,← Module.End.mul_apply,← map_mul,hu,map_add,
    LinearMap.add_apply,hyU,add_zero,show oddAct (C (d:ℤ)) = _ from aeval_C oddShift _,
    Module.algebraMap_end_apply,← smul_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    Nat.cast_mul,mul_comm (m:ℤ)]
  exact mul_dvd_mul_left _ (hxy k)

end TongWorld.ArithmeticCuts
