import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # A cubic factor condition for the group of order seven -/

namespace TongWorld.ArithmeticCuts

private def sevenPoly {R : Type*} [CommRing R] (x : R) : R := x^3+x^2-2*x-1

/-- The trace of a primitive seventh root solves the real cyclotomic cubic. -/
private lemma seven_trace {K : Type*} [Field K] {z : K}
    (hz : z ≠ 0) (hne : z ≠ 1) (h7 : z^7 = 1) : sevenPoly (z + z⁻¹) = 0 := by
  have he : (z-1)*z^3 * sevenPoly (z+z⁻¹) = z^7-1 := by
    unfold sevenPoly
    field_simp
    ring
  rw [h7, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne) (pow_ne_zero _ hz))

/-- Over the quadratic extension, Frobenius fixes the seventh root or interchanges it
with its inverse. The trace therefore belongs to the prime field. -/
private theorem seven_split_prime {p : ℕ} [Fact p.Prime] (hg : p%7 = 1 ∨ p%7 = 6) :
    ∃ x : ℤ, (p : ℤ) ∣ sevenPoly x := by
  let K := GaloisField p 2
  letI : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hd : 7 ∣ Nat.card Kˣ := by
    rw [Nat.card_units, GaloisField.card p 2 (by decide)]
    have hp : 1 ≤ p := (Fact.out : p.Prime).pos
    apply (Nat.modEq_iff_dvd' (one_le_pow₀ hp : 1 ≤ p^2)).mp
    change 1%7 = p^2%7
    rw [Nat.pow_mod p]
    rcases hg with h|h <;> rw [h]
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 7 hd
  let z : K := u
  have ho : orderOf z = 7 := orderOf_units.trans hu
  have h7 : z^7 = 1 := by rw [← ho, pow_orderOf_eq_one]
  have hne : z ≠ 1 := by
    intro he
    rw [he, orderOf_one] at ho
    contradiction
  have hfix : (z+z⁻¹)^p = z+z⁻¹ := by
    rw [add_pow_char, inv_pow, pow_eq_pow_mod p h7]
    rcases hg with h|h
    · rw [h, pow_one]
    · have hinv : z^6 = z⁻¹ := eq_inv_of_mul_eq_one_right
        (by rw [← pow_succ', h7])
      rw [h, hinv, inv_inv, add_comm]
  obtain ⟨x,hx⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr hfix)
  refine ⟨x, (CharP.intCast_eq_zero_iff K p _).mp ?_⟩
  simpa only [sevenPoly, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_add,
    Int.cast_one, Int.cast_ofNat, hx] using seven_trace (z := z) u.ne_zero hne h7

/-- The only possible common prime factor of the cubic and its derivative is seven. -/
private lemma seven_simple {p : ℕ} [Fact p.Prime] (h7 : p ≠ 7)
    (x : ZMod p) (hx : sevenPoly x = 0) : 3*x^2+2*x-2 ≠ 0 := by
  have hp : (7 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 7 := fun h => h7 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_seven).mp h)
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_zmod_eq_zero_iff_dvd 7 p).mp hn
  intro h
  unfold sevenPoly at hx
  have he : 7 * (2*x+1) = 0 := by linear_combination (3*x+1)*h - 9*hx
  have hr := (mul_eq_zero.mp he).resolve_left hp
  apply one_ne_zero (α := ZMod p)
  linear_combination 8*hx - (4*x^2+2*x-9)*hr

private theorem seven_split_power {p : ℕ} [Fact p.Prime] (h7 : p ≠ 7)
    (hg : p%7 = 1 ∨ p%7 = 6) (n : ℕ) :
    ∃ x : ℤ, (p:ℤ)^(n+1) ∣ sevenPoly x := by
  induction n with
  | zero => simpa only [zero_add, pow_one] using seven_split_prime hg
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    have hv : (p:ℤ) ∣ sevenPoly x := (dvd_pow (dvd_refl _) n.succ_ne_zero).trans hx
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hv
    have hu := seven_simple h7 (x:ZMod p) (by
      simpa only [sevenPoly, Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_sub,
        Int.cast_one, Int.cast_ofNat] using he)
    let y : ℤ := ((3*(x:ZMod p)^2+2*x-2)⁻¹).val
    have hy : (p:ℤ) ∣ 1 - y*(3*x^2+2*x-2) + y^2*sevenPoly x*(3*x+1) - y^3*sevenPoly x^2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_ofNat,
        Int.cast_pow, he, y, Int.cast_natCast, ZMod.natCast_zmod_val, inv_mul_cancel₀ hu,
        mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_self, add_zero, sub_zero]
    refine ⟨x - y*sevenPoly x, ?_⟩
    rw [pow_succ]
    convert mul_dvd_mul hx hy using 1
    unfold sevenPoly
    ring

private theorem seven_zmod_root {m : ℕ} (h7 : ¬ 49 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 7 → p%7 = 1 ∨ p%7 = 6) :
    ∃ a : ZMod m, sevenPoly a = 0 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | h0 => exact (h7 (dvd_zero _)).elim
  | h1 => exact ⟨0, Subsingleton.elim _ _⟩
  | hp p n hp hn =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    by_cases h : p = 7
    · subst p
      have hk : k = 0 := by
        by_contra! h
        exact h7 (pow_dvd_pow 7 (by omega : 2 ≤ k+1))
      subst k
      rw [pow_one]
      exact ⟨2, by decide⟩
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,hx⟩ := seven_split_power h (hg p hp (dvd_pow (dvd_refl p) k.succ_ne_zero) h) k
    refine ⟨x, ?_⟩
    rw [← Nat.cast_pow] at hx
    simpa only [sevenPoly, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_pow, Int.cast_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  | h a b _ _ hab iha ihb =>
    obtain ⟨x,hx⟩ := iha (fun hd => h7 (dvd_mul_of_dvd_left hd b))
      (fun p hp hd => hg p hp (dvd_mul_of_dvd_left hd b))
    obtain ⟨y,hy⟩ := ihb (fun hd => h7 (dvd_mul_of_dvd_right hd a))
      (fun p hp hd => hg p hp (dvd_mul_of_dvd_right hd a))
    let e := ZMod.chineseRemainder hab
    obtain ⟨z,hz⟩ := e.surjective (x,y)
    refine ⟨z, e.injective ?_⟩
    simp only [sevenPoly, map_mul, map_sub, map_ofNat, map_one, map_add, map_pow, map_zero, hz]
    exact Prod.ext hx hy

/-- The real seventh cyclotomic cubic has a root modulo every product of
prime powers split modulo seven and at most one additional factor seven. -/
theorem seven_root {m : ℕ} (hm : 2 ≤ m) (h7 : ¬ 49 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 7 → p%7 = 1 ∨ p%7 = 6) :
    ∃ a : ℕ, (m:ℤ) ∣ (a:ℤ)^3 + (a:ℤ)^2 - 2*(a:ℤ) - 1 := by
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨x,hx⟩ := seven_zmod_root h7 hg
  refine ⟨x.val, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [sevenPoly, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] using hx

end TongWorld.ArithmeticCuts
