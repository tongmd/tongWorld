import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Conjugate quintic factors for the eleven-cycle -/

namespace TongWorld.ArithmeticCuts

private def gaussEleven {K : Type*} [CommRing K] (x : K) := x^2 + x + 3

/-- The Gaussian period of the five quadratic residues modulo eleven. -/
private theorem eleven_period {K : Type*} [Field K] (z : K)
    (hne : z ≠ 1) (h11 : z^11 = 1) : gaussEleven (z+z^3+z^4+z^5+z^9) = 0 := by
  have h : (z-1)*gaussEleven (z+z^3+z^4+z^5+z^9) = (z^8-z^7+2*z^4-2*z+3)*(z^11-1) := by
    unfold gaussEleven
    ring
  rw [h11, sub_self, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- Frobenius fixes the period when p has order five modulo eleven. -/
private theorem eleven_gauss_prime {p : ℕ} [Fact p.Prime]
    (hg : p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 9) :
    ∃ x : ℤ, (p : ℤ) ∣ gaussEleven x := by
  let K := GaloisField p 5
  letI : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  have hd : 11 ∣ Nat.card Kˣ := by
    rw [Nat.card_units, GaloisField.card p 5 (by decide)]
    have hp : 1 ≤ p := (Fact.out : p.Prime).pos
    apply (Nat.modEq_iff_dvd' (one_le_pow₀ hp : 1 ≤ p^5)).mp
    change 1%11 = p^5%11
    rw [Nat.pow_mod p]
    rcases hg with h|h|h|h <;> rw [h]
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 11 hd
  let z : K := u
  have ho : orderOf z = 11 := orderOf_units.trans hu
  have h11 : z^11 = 1 := by rw [← ho, pow_orderOf_eq_one]
  have hne : z ≠ 1 := by
    intro he
    rw [he, orderOf_one] at ho
    contradiction
  have hfix : (z+z^3+z^4+z^5+z^9)^p = z+z^3+z^4+z^5+z^9 := by
    rw [add_pow_char, add_pow_char, add_pow_char, add_pow_char,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, pow_eq_pow_mod p h11,
      pow_eq_pow_mod (3*p) h11, pow_eq_pow_mod (4*p) h11,
      pow_eq_pow_mod (5*p) h11, pow_eq_pow_mod (9*p) h11,
      Nat.mul_mod 3 p, Nat.mul_mod 4 p, Nat.mul_mod 5 p, Nat.mul_mod 9 p]
    rcases hg with h|h|h|h <;> rw [h] <;> norm_num <;> ring
  obtain ⟨x,hx⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr hfix)
  refine ⟨x, (CharP.intCast_eq_zero_iff K p _).mp ?_⟩
  simpa only [gaussEleven, Int.cast_pow, Int.cast_add, Int.cast_ofNat, hx] using
    eleven_period z hne h11

private theorem eleven_gauss_power {p : ℕ} [Fact p.Prime]
    (hg : p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 9) (n : ℕ) :
    ∃ x : ℤ, (p : ℤ)^(n+1) ∣ gaussEleven x := by
  induction n with
  | zero => simpa only [zero_add, pow_one] using eleven_gauss_prime hg
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    have hv : (p:ℤ) ∣ gaussEleven x := (dvd_pow (dvd_refl _) n.succ_ne_zero).trans hx
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hv
    have hu : 2*(x:ZMod p)+1 ≠ 0 := by
      have h11 : (11:ZMod p) ≠ 0 := by
        have hn : ¬ p ∣ 11 := fun h => (show p ≠ 11 by omega)
          ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_eleven).mp h)
        simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_zmod_eq_zero_iff_dvd 11 p).mp hn
      intro h
      apply h11
      simp only [gaussEleven, Int.cast_pow, Int.cast_add, Int.cast_ofNat] at he
      linear_combination 4*he - (2*(x:ZMod p)+1)*h
    let y : ℤ := ((2*(x:ZMod p)+1)⁻¹).val
    have hy : (p:ℤ) ∣ 1 - y*(2*x+1) + y^2*gaussEleven x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_ofNat,
        Int.cast_pow, he, y, Int.cast_natCast, ZMod.natCast_zmod_val, inv_mul_cancel₀ hu,
        mul_zero, sub_self, add_zero]
    refine ⟨x - y*gaussEleven x, ?_⟩
    rw [pow_succ]
    convert mul_dvd_mul hx hy using 1
    unfold gaussEleven
    ring

open Polynomial

private noncomputable def elevenQuintic {A : Type*} [CommRing A] (x : A) : A[X] :=
  X^5 + (-C x*X^4 - X^3 + X^2 - (C x+1)*X - 1)

private theorem eleven_quintic_product {A : Type*} [CommRing A] (x : A) (hx : gaussEleven x = 0) :
    (X-1) * elevenQuintic (-1-x) * elevenQuintic x = X^11-1 := by
  have h := congrArg (C : A →+* A[X]) hx
  unfold gaussEleven at h
  simp only [_root_.map_add, _root_.map_pow, _root_.map_ofNat, _root_.map_zero] at h
  unfold elevenQuintic
  rw [_root_.map_sub, _root_.map_neg, _root_.map_one]
  linear_combination -(X-1)*(X^4+X)^2 * h

private theorem eleven_quintic_spec {A : Type*} [CommRing A] [Nontrivial A] (x : A) :
    (elevenQuintic x).Monic ∧ (elevenQuintic x).natDegree = 5 := by
  unfold elevenQuintic
  refine ⟨monic_X_pow_add ?_, ?_⟩
  · apply lt_of_le_of_lt (b := ((4:ℕ):WithBot ℕ))
    · compute_degree!
    · norm_num
  · compute_degree!

/-- In the four order-five residue classes, split the eleven-cycle over every prime power. -/
theorem eleven_gauss {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hg : p%11 = 3 ∨ p%11 = 4 ∨ p%11 = 5 ∨ p%11 = 9) :
    ∃ P Q : Polynomial (ZMod (p^k)), P.Monic ∧ P.natDegree = 6 ∧
      Q.Monic ∧ Q.natDegree = 5 ∧ P*Q = X^11 - 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (1 < p^k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hx0 : ∃ x : ℤ, (p:ℤ)^k ∣ gaussEleven x := by rw [hn]; exact eleven_gauss_power hg n
  obtain ⟨x,hx⟩ := hx0
  rw [← Nat.cast_pow] at hx
  let t : ZMod (p^k) := x
  have ht : gaussEleven t = 0 := by
    simpa only [t, gaussEleven, Int.cast_pow, Int.cast_add, Int.cast_ofNat] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  obtain ⟨hq,dq⟩ := eleven_quintic_spec t
  obtain ⟨hr,dr⟩ := eleven_quintic_spec (-1-t)
  have hl : (X-1 : Polynomial (ZMod (p^k))).Monic := by
    simpa using monic_X_sub_C (1:ZMod (p^k))
  have dl : (X-1 : Polynomial (ZMod (p^k))).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1:ZMod (p^k))
  exact ⟨_, _, hl.mul hr, by rw [hl.natDegree_mul hr, dl, dr], hq, dq, eleven_quintic_product t ht⟩

end TongWorld.ArithmeticCuts
