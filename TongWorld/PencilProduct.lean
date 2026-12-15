import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Multiplication of coefficient vectors modulo X^n -/

namespace TongWorld.ArithmeticCuts.Pencil
open Finset
variable {n : ℕ} {K : Type*} [Field K]

abbrev V (n : ℕ) (K : Type*) := Fin n → K

/-- Multiplication in the truncated polynomial ring on coefficient vectors. -/
def prod : V n K →ₗ[K] V n K →ₗ[K] V n K where
  toFun f :=
    { toFun := fun x k => ∑ i, ∑ j, if i.val+j.val=k.val then f i*x j else 0
      map_add' := by
        intro x y
        funext k
        simp only [Pi.add_apply,mul_add,ite_add_zero,sum_add_distrib]
      map_smul' := by
        intro c x
        funext k
        simp only [Pi.smul_apply,smul_eq_mul,mul_sum,mul_ite,mul_zero,RingHom.id_apply]
        simp only [mul_left_comm] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro x
    funext k
    simp only [Pi.add_apply,LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,add_mul,
      ite_add_zero,sum_add_distrib]
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro x
    funext k
    simp only [Pi.smul_apply,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
      RingHom.id_apply,smul_eq_mul,mul_sum,mul_ite,mul_zero,mul_assoc]

theorem prod_apply (f x : V n K) (k : Fin n) :
    prod f x k = ∑ i, ∑ j, if i.val+j.val=k.val then f i*x j else 0 := rfl

theorem prod_comm (f x : V n K) : prod f x = prod x f := by
  funext k
  rw [prod_apply,prod_apply,sum_comm]
  simp only [add_comm,mul_comm]

private theorem ite_sum {α : Type} [Fintype α] (P : Prop) [Decidable P] (f : α → K) :
    (if P then ∑ i, f i else 0) = ∑ i, if P then f i else 0 := by
  by_cases h : P <;> simp [h]

private theorem triple (f g x : V n K) (k : Fin n) :
    prod f (prod g x) k =
      ∑ i, ∑ j, ∑ r, if i.val+j.val+r.val=k.val then f i*(g j*x r) else 0 := by
  simp only [prod_apply,mul_sum,ite_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : j.val+r.val < n
  · let a : Fin n := ⟨j.val+r.val,h⟩
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [a,add_assoc]
    · intro b _ hb
      have : j.val+r.val ≠ b.val := fun e => hb (Fin.ext e.symm)
      simp [this]
  · have : i.val+j.val+r.val ≠ k.val := by omega
    rw [if_neg this]
    exact sum_eq_zero fun b _ => by simp [show j.val+r.val ≠ b.val by omega]

theorem prod_swap (f g x : V n K) : prod f (prod g x) = prod g (prod f x) := by
  funext k
  rw [triple,triple,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ =>
    by rw [Nat.add_comm j.val i.val,mul_left_comm]

end TongWorld.ArithmeticCuts.Pencil
