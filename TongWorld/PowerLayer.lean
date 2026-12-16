import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic

/-! # Layers of a translated prime-power period polynomial -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open Polynomial

def ramPeriod (n : ℕ) : ℤ[X] := (X+1)^n - 1

def ramLayer (p a : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, ((X+1)^(p^a))^i

variable {n p : ℕ}

private theorem translated_pow_degree (n : ℕ) :
    ((X+1 : ℤ[X])^n).natDegree = n := by
  simpa only [C_1] using natDegree_pow_X_add_C n (1 : ℤ)

theorem ramPeriod_monic (hn : 0 < n) : (ramPeriod n).Monic := by
  have hx : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  exact (hx.pow n).sub_of_left (degree_lt_degree (by rwa [natDegree_one,translated_pow_degree]))

theorem ramPeriod_natDegree (hn : 0 < n) : (ramPeriod n).natDegree = n := by
  unfold ramPeriod
  rw [natDegree_sub_eq_left_of_natDegree_lt,translated_pow_degree]
  rwa [natDegree_one,translated_pow_degree]

theorem ramPeriod_step (p a : ℕ) :
    ramPeriod (p^(a+1)) = ramLayer p a * ramPeriod (p^a) := by
  unfold ramPeriod ramLayer
  rw [geom_sum_mul,← pow_mul,pow_succ]

theorem ramLayer_monic (hp : p.Prime) (a : ℕ) : (ramLayer p a).Monic := by
  apply (ramPeriod_monic (pow_pos hp.pos a)).of_mul_monic_right
  rw [← ramPeriod_step]
  exact ramPeriod_monic (pow_pos hp.pos _)

theorem ramLayer_natDegree (hp : p.Prime) (a : ℕ) :
    (ramLayer p a).natDegree = p^(a+1) - p^a := by
  have h := (ramLayer_monic hp a).natDegree_mul (ramPeriod_monic (pow_pos hp.pos a))
  rw [← ramPeriod_step,ramPeriod_natDegree (pow_pos hp.pos _),
    ramPeriod_natDegree (pow_pos hp.pos _)] at h
  exact (Nat.sub_eq_of_eq_add h).symm

theorem ramLayer_coeff_zero (p a : ℕ) : (ramLayer p a).coeff 0 = p := by
  simp [ramLayer,coeff_zero_eq_eval_zero,eval_finset_sum]

theorem ramPeriod_map (hp : p.Prime) (a : ℕ) :
    (ramPeriod (p^a)).map (Int.castRingHom (ZMod p)) = X^(p^a) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [ramPeriod,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_add,map_X,
    Polynomial.map_one,add_pow_char_pow _ _ p a,one_pow,add_sub_cancel_right]

theorem ramLayer_map (hp : p.Prime) (a : ℕ) :
    (ramLayer p a).map (Int.castRingHom (ZMod p)) = X^(p^(a+1) - p^a) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (ramPeriod_step p a)
  rw [Polynomial.map_mul,ramPeriod_map hp,ramPeriod_map hp] at h
  have hle : p^a ≤ p^(a+1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ _)
  apply mul_right_cancel₀ (pow_ne_zero (p^a) (X_ne_zero : (X : (ZMod p)[X]) ≠ 0))
  rw [← pow_add,Nat.sub_add_cancel hle]
  exact h.symm

end TongWorld.ArithmeticCuts
end
