import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Algebra.BigOperators.Intervals

/-! # Reciprocal quadratic factors of a prime cycle over the prime field -/

namespace TongWorld.ArithmeticCuts

open Polynomial Finset

/-- Split off the trivial root and pair the first half of the remaining
powers with the second half in reverse order. -/
private theorem odd_pairs {r : ℕ} {K : Type*} [Field K] {z : K}
    (hz : IsPrimitiveRoot z (2*r+1)) :
    (X^(2*r+1) - 1 : K[X]) = (X-1) * ∏ i : Fin r,
      (X^2 - C (z^(i.val+1) + (z^(i.val+1))⁻¹)*X + 1) := by
  have hex := X_pow_sub_C_eq_prod hz (Nat.succ_pos _) (one_pow (2*r+1) : (1 : K)^(2*r+1) = 1)
  simp only [map_one, mul_one] at hex
  rw [hex, Finset.prod_range_succ', pow_zero, map_one, mul_comm]
  congr 1
  rw [two_mul, Finset.prod_range_add, ← Finset.prod_range_reflect
    (fun i => (X - C (z^(r+i+1)))) r, ← Finset.prod_mul_distrib]
  rw [← Fin.prod_univ_eq_prod_range (fun i =>
    (X - C (z^(i+1))) * (X - C (z^(r+(r-1-i)+1)))) r]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpair : z^(i.val+1) * z^(r+(r-1-i.val)+1) = 1 := by
    rw [← pow_add, show i.val+1+(r+(r-1-i.val)+1) = 2*r+1 by omega, hz.pow_eq_one]
  have hinv : z^(r+(r-1-i.val)+1) = (z^(i.val+1))⁻¹ :=
    eq_inv_of_mul_eq_one_right hpair
  rw [← hinv, map_add]
  have he : C (z^(i.val+1)) * C (z^(r+(r-1-i.val)+1)) = (1 : K[X]) := by
    rw [← map_mul, hpair, map_one]
  calc
    _ = X^2 - (C (z^(i.val+1)) + C (z^(r+(r-1-i.val)+1)))*X +
        C (z^(i.val+1)) * C (z^(r+(r-1-i.val)+1)) := by ring
    _ = _ := by rw [he]

/-- The order condition makes Frobenius preserve each reciprocal pair. -/
private theorem odd_trace {p n : ℕ} [Fact p.Prime] (hn : n.Prime)
    (h : p^2 ≡ 1 [MOD n]) {z : GaloisField p 2} (hz : z^n = 1) :
    ∃ a : ZMod p, algebraMap (ZMod p) (GaloisField p 2) a = z + z⁻¹ := by
  letI : Fact n.Prime := ⟨hn⟩
  have hp : (p : ZMod n)^2 = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hfix : (z + z⁻¹)^p = z + z⁻¹ := by
    rw [add_pow_char, inv_pow]
    rcases sq_eq_one_iff.mp hp with hp|hp
    · have hm : p % n = 1 % n := (ZMod.natCast_eq_natCast_iff' _ _ _).mp
        (by simpa only [Nat.cast_one] using hp)
      rw [pow_eq_pow_mod p hz, hm, ← pow_eq_pow_mod 1 hz, pow_one]
    · have hd : n ∣ p+1 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
        (by rw [Nat.cast_add, Nat.cast_one, hp, neg_add_cancel])
      have hi : z^p = z⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← pow_succ']
        obtain ⟨k,hk⟩ := hd
        rw [hk, pow_mul, hz, one_pow]
      rw [hi, inv_inv, add_comm]
  obtain ⟨a,ha⟩ := (mem_bot_iff_intCast p (GaloisField p 2)).mp
    ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr hfix)
  exact ⟨a, by rw [map_intCast, ha]⟩

/-- If the characteristic has order at most two modulo the odd prime
cycle length, the nontrivial roots pair into quadratics over the base field. -/
theorem odd_prime_factors {r p : ℕ} [Fact p.Prime] (hn : (2*r+1).Prime)
    (h : p^2 ≡ 1 [MOD 2*r+1]) :
    ∃ a : Fin r → ZMod p, (X^(2*r+1) - 1 : Polynomial (ZMod p)) =
      (X-1) * ∏ i, (X^2 - C (a i)*X + 1) := by
  let K := GaloisField p 2
  letI : Fact (2*r+1).Prime := ⟨hn⟩
  have hd : 2*r+1 ∣ Nat.card Kˣ := by
    rw [Nat.card_units, GaloisField.card p 2 (by decide)]
    exact (Nat.modEq_iff_dvd' (one_le_pow₀ (Fact.out : p.Prime).pos)).mp h.symm
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (2*r+1) hd
  let z : K := u
  have ho : orderOf z = 2*r+1 := orderOf_units.trans hu
  have hz : IsPrimitiveRoot z (2*r+1) := ho ▸ IsPrimitiveRoot.orderOf z
  have hroot (i : Fin r) : (z^(i.val+1))^(2*r+1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  choose a ha using fun i : Fin r => odd_trace hn h (hroot i)
  refine ⟨a, ?_⟩
  let f := algebraMap (ZMod p) K
  apply Polynomial.map_injective f f.injective
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_pow, map_X, Polynomial.map_one, map_C, f, K, ha]
  exact odd_pairs hz

end TongWorld.ArithmeticCuts
