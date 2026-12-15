import TongWorld.OddInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Distinct integer lifts of the reciprocal quadratic factors -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- Place the coefficients in successive disjoint intervals of length
`m`, reserving the first factor for the cubic with the trivial root. -/
theorem odd_reps {l m : ℕ} (hm : 2 ≤ m) (x : Fin (l+2) → ZMod m)
    (hx : (X^(2*(l+2)+1) - 1 : Polynomial (ZMod m)) =
      (X-1) * ∏ i, (X^2 - C (x i)*X + 1)) :
    ∃ (c : ℕ) (a : Fin (l+1) → ℤ), 3 ≤ c ∧ Function.Injective a ∧
      (∀ i, 3 ≤ a i) ∧ (∀ i, (c:ℤ) ≠ a i) ∧
      (((X-1) * oddQuad c * (∏ i, oddQuad (a i))).map (Int.castRingHom (ZMod m)) =
        X^(2*(l+2)+1)-1) := by
  letI : NeZero m := ⟨by omega⟩
  let u := fun i : Fin (l+2) => (x i).val + m*(i.val+2)
  have hlt : StrictMono u := by
    intro i j hij
    have h : i.val+2+1 ≤ j.val+2 := by omega
    have hmul := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at hmul
    have hi := (x i).val_lt
    unfold u
    omega
  have hu (i) : 3 ≤ u i := by
    have h := Nat.mul_le_mul_left m (show 2 ≤ i.val+2 by omega)
    unfold u
    omega
  have hmap (i) : (oddQuad (u i)).map (Int.castRingHom (ZMod m)) =
      X^2 - C (x i)*X + 1 := by
    rw [oddQuad, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      map_C, Polynomial.map_pow, map_X, Polynomial.map_one]
    simp [u]
  refine ⟨u 0, fun i => (u i.succ : ℤ), hu 0, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h := hlt.injective (Nat.cast_injective (R := ℤ) hij)
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  · intro i
    change 3 ≤ (u i.succ : ℤ)
    exact_mod_cast hu i.succ
  · intro i h
    exact i.succ_ne_zero (hlt.injective (Nat.cast_injective (R := ℤ) h)).symm
  · rw [Fin.prod_univ_succ] at hx
    rw [hx, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_sub, map_X, Polynomial.map_one, Polynomial.map_prod, hmap, mul_assoc]
    simp only [hmap]

end TongWorld.ArithmeticCuts
