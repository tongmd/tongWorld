import TongWorld.TwistedTable
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Choose

/-! # Integral lifts of weighted addition on dependent products -/

namespace TongWorld.ArithmeticCuts

/-- Multiplying the coordinate lifts gives one real summand per element
of the product group. The weight on the support is the product of the
coordinate weights, including the empty product. -/
theorem twisted_product {J : Type*} [Fintype J] [DecidableEq J] (G : J → Type*)
    [∀ t, Fintype (G t)] [∀ t, DecidableEq (G t)] [∀ t, AddCommGroup (G t)]
    {m : ℕ} (s : ∀ t, G t → G t → ℤ) (h : ∀ t, TwistedTable (G t) m (s t)) :
    TwistedTable (∀ t, G t) m (fun i j => ∏ t, s t (i t) (j t)) := by
  unfold TwistedTable at h
  choose a b c U hu using h
  refine ⟨fun l i => ∏ t, a t (l t) (i t),fun l j => ∏ t, b t (l t) (j t),
    fun l k => ∏ t, c t (l t) (k t),fun i j k => ∏ t, U t (i t) (j t) (k t),
    fun i j k => ?_,fun i j k => ?_⟩
  · simp only [← Finset.prod_mul_distrib,Int.cast_prod]
    rw [← Fintype.prod_sum (fun t (l : G t) => a t l (i t) * b t l (j t) * c t l (k t))]
    exact Finset.prod_congr rfl fun t _ => (hu t).1 _ _ _
  · have hm (t : J) := (hu t).2 (i t) (j t) (k t)
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,Int.cast_ite,
      Int.cast_zero] at hm
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,Int.cast_prod,
      Int.cast_ite,Int.cast_zero,hm,Fintype.prod_ite_zero,funext_iff,Pi.add_apply]

end TongWorld.ArithmeticCuts
