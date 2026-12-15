import TongWorld.WindowUpper
import TongWorld.ResidueCover

/-! # A sequence lift from a splitting polynomial -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- A modular splitting of the spike has an integral representative
annihilated exactly by P, with complementary sequence killed by Q modulo m. -/
theorem residue_start {n m d : ℕ} [NeZero n] {P Q : ℤ[X]} (hp : P.Monic)
    (W : (ZMod m)[X]) (hP : X^n - 1 ∣ P.map (Int.castRingHom (ZMod m))*W)
    (hQ : X^n - 1 ∣ Q.map (Int.castRingHom (ZMod m))*(C (d:ZMod m)-W)) :
    ∃ z : ℕ → ℤ, oddAct P z = 0 ∧
      ∀ k, (m:ℤ) ∣ oddAct Q ((d:ℤ) • cycleSpike n - z) k := by
  obtain ⟨V,hV⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod m))
    ZMod.intCast_surjective W
  have h0 : oddAct (X^n-1) (cycleSpike n) = 0 := by
    funext k
    simpa only [Nat.cast_zero,zero_dvd_iff,Pi.zero_apply] using
      odd_act_spike (m:=0) (n:=n) (X^n-1) (by simp) k
  let x := oddAct V (cycleSpike n)
  have hx (k : ℕ) : (m:ℤ) ∣ oddAct P x k := by
    unfold x
    rw [← Module.End.mul_apply,← map_mul]
    exact window_multiple (by simpa [hV] using hP) _ h0 k
  have hqx (k : ℕ) : (m:ℤ) ∣ oddAct Q ((d:ℤ) • cycleSpike n - x) k := by
    have he : (d:ℤ) • cycleSpike n - x = oddAct (C (d:ℤ)-V) (cycleSpike n) := by
      rw [map_sub,LinearMap.sub_apply,show oddAct (C (d:ℤ)) = _ from aeval_C oddShift _,
        Module.algebraMap_end_apply]
    rw [he,← Module.End.mul_apply,← map_mul]
    exact window_multiple (by simpa [hV] using hQ) _ h0 k
  obtain ⟨z,hz,hxz⟩ := window_exact hp x hx
  refine ⟨z,hz,fun k => ?_⟩
  rw [← sub_add_sub_cancel ((d:ℤ) • cycleSpike n) x z,map_add,Pi.add_apply]
  refine dvd_add (hqx k) ?_
  rw [window_coeff (Nat.lt_succ_self Q.natDegree)]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hxz (k+i)) _

end TongWorld.ArithmeticCuts
