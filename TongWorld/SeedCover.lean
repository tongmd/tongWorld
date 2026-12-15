import TongWorld.ResidueStart
import TongWorld.ResidueBezout

/-! # Local initial conditions for two monic recurrences -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- Every monic lifting of a prescribed pair at modulus m*d admits a
sequence annihilated exactly by the first lift. Its difference from
the scaled periodic spike is annihilated modulo m*d by the second. -/
def SeedCover (n m L R d : ℕ) : Prop :=
  ∃ A B : ℤ[X], A.Monic ∧ A.natDegree=L ∧ B.Monic ∧ B.natDegree=R ∧
    ∀ P Q : ℤ[X], P.Monic →
      P.map (Int.castRingHom (ZMod (m*d))) = A.map (Int.castRingHom (ZMod (m*d))) →
      Q.map (Int.castRingHom (ZMod (m*d))) = B.map (Int.castRingHom (ZMod (m*d))) →
      ∃ z : ℕ → ℤ, oddAct P z = 0 ∧
        ∀ k, (↑(m*d:ℕ):ℤ) ∣ oddAct Q ((d:ℤ) • cycleSpike n - z) k

variable {n m L R d : ℕ}

/-- A Bézout identity modulo the enlarged modulus suffices, while the
period divisibility is required only at the original modulus. -/
theorem seed_bezout [NeZero n] (A B U V : ℤ[X])
    (ha : A.Monic) (da : A.natDegree=L) (hb : B.Monic) (db : B.natDegree=R)
    (h : X^n - 1 ∣ (A*B).map (Int.castRingHom (ZMod m)))
    (he : (B*U + A*V).map (Int.castRingHom (ZMod (m*d))) = C (d : ZMod (m*d))) :
    SeedCover n m L R d := by
  refine ⟨A,B,ha,da,hb,db,fun P Q hp hP hQ => ?_⟩
  have h0 : oddAct (X^n-1) (cycleSpike n) = 0 := by
    funext k
    simpa only [Nat.cast_zero,zero_dvd_iff,Pi.zero_apply] using odd_act_spike (m:=0) (n:=n) (X^n-1) (by simp) k
  have hr : ∀ k, (m:ℤ) ∣ oddAct P (oddAct Q (cycleSpike n)) k := by
    intro k
    rw [← Module.End.mul_apply,← map_mul]
    apply window_multiple _ _ h0 k
    rw [Polynomial.map_mul,window_restrict (dvd_mul_right m d) hP,
      window_restrict (dvd_mul_right m d) hQ,← Polynomial.map_mul]
    simpa using h
  obtain ⟨y,hy,hxy⟩ := window_exact hp _ hr
  have hdiv : P.map (Int.castRingHom (ZMod (m*d))) ∣
      (C (d:ℤ) - Q*U).map (Int.castRingHom (ZMod (m*d))) := by
    rw [Polynomial.map_sub,Polynomial.map_mul,hQ,hP,map_C,_root_.map_natCast,← he,
      Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,add_sub_cancel_left]
    exact dvd_mul_right _ _
  refine ⟨oddAct U y,?_,fun k => ?_⟩
  · rw [← Module.End.mul_apply,← map_mul,mul_comm,map_mul,Module.End.mul_apply,hy,map_zero]
  have hu := window_multiple hdiv y hy k
  rw [map_sub,LinearMap.sub_apply,show oddAct (C (d:ℤ)) = _ from aeval_C oddShift _,
    Module.algebraMap_end_apply,map_mul,Module.End.mul_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul] at hu
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ← sub_add_sub_cancel _ ((d:ℤ) * y k)]
  refine dvd_add ?_ hu
  rw [← mul_sub,Nat.cast_mul,mul_comm (m:ℤ)]
  exact mul_dvd_mul_left _ (hxy k)

end TongWorld.ArithmeticCuts
