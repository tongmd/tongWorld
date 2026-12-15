import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Arbitrarily large logarithmic mass of primes congruent to three modulo four -/

namespace TongWorld.ArithmeticCuts
open ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- The logarithmic mass on finite sets of primes congruent to three
modulo four is unbounded. -/
theorem inert_mass (C : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p % 4 = 3) ∧
      (C:ℝ) < ∑ p ∈ S, Real.log p / p := by
  let a : ZMod 4 := -1
  let f (p : ℕ) : ℝ := (if p.Prime then residueClass a p else 0) / p
  have hu : IsUnit a := isUnit_one.neg
  have hnon : 0 ≤ f := by
    intro p
    change 0 ≤ (if p.Prime then residueClass a p else 0) / (p:ℝ)
    exact div_nonneg (ite_nonneg (residueClass_nonneg _ _) le_rfl) (Nat.cast_nonneg _)
  by_contra! h
  apply not_summable_residueClass_prime_div hu
  refine summable_of_sum_le (c := (C:ℝ)) hnon fun U => ?_
  let S := U.filter (fun p : ℕ => p.Prime ∧ (p : ZMod 4) = a)
  have hs (p : ℕ) (hp : p ∈ S) : Nat.Prime p ∧ p % 4 = 3 := by
    obtain ⟨hprime,ha⟩ := (Finset.mem_filter.mp hp).2
    refine ⟨hprime,?_⟩
    rw [← ZMod.val_natCast, ha]
    decide
  refine le_trans ?_ (h S hs)
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ => le_of_eq ?_
  by_cases hp : p.Prime
  · by_cases ha : (p : ZMod 4) = a <;>
      simp [f, hp, ha, residueClass, Set.indicator, vonMangoldt_apply_prime hp]
  · simp [f,hp]

end TongWorld.ArithmeticCuts
