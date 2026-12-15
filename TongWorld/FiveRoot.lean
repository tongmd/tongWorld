import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A root condition at the split primes for the group of order five -/

namespace TongWorld.ArithmeticCuts

private def splitQuad {R : Type*} [CommRing R] (x : R) : R := 5*x^2 + 5*x + 1

private theorem split_derivative {R : Type*} [CommRing R] (x : R) :
    (10*x+5)^2 = 20 * splitQuad x + 5 := by
  unfold splitQuad
  ring

private theorem prime_five_ne {p : ℕ} [Fact p.Prime] (h5 : p ≠ 5) :
    (5:ZMod p) ≠ 0 := by
  have h : ¬ p ∣ 5 := fun hd => h5 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_five).mp hd)
  simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_zmod_eq_zero_iff_dvd 5 p).mp h

private theorem split_prime {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hg : ¬(p%5=2 ∨ p%5=3)) : ∃ x : ZMod p, splitQuad x = 0 := by
  have hp : Nat.Prime p := Fact.out
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hp5 : ¬ 5 ∣ p := fun h => h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h).symm
  have hres : p%5=1 ∨ p%5=4 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hp5
    omega
  have hs : IsSquare (p:ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    rcases hres with h|h
    · rw [h]; exact ⟨1,by decide⟩
    · rw [h]; exact ⟨2,by decide⟩
  have hsq : IsSquare (5:ZMod p) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 5%4=1) h2).mp hs
  obtain ⟨r,hr⟩ := IsSquare.exists_sq _ hsq
  have htwo : (2:ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp h
  have ht : (10:ZMod p) ≠ 0 := by
    rw [show (10:ZMod p) = 2*5 by ring]
    exact mul_ne_zero htwo (prime_five_ne h5)
  have hw : (20:ZMod p) ≠ 0 := by
    rw [show (20:ZMod p) = 2*10 by ring]
    exact mul_ne_zero htwo ht
  let x := (r-5)/10
  have hx : 10*x+5 = r := by
    dsimp only [x]
    rw [mul_div_cancel₀ _ ht, sub_add_cancel]
  refine ⟨x,mul_left_cancel₀ hw ?_⟩
  rw [mul_zero]
  have hl := split_derivative x
  rw [hx,← hr] at hl
  exact (add_left_inj (5:ZMod p)).mp (hl.symm.trans (zero_add _).symm)

/-- Lift by subtracting the old residual times a modular inverse of
the derivative. Its square is congruent to five at every root. -/
private theorem split_power {p : ℕ} [Fact p.Prime] (h5 : p ≠ 5)
    (hr : ∃ x : ZMod p, splitQuad x = 0) (n : ℕ) :
    ∃ x : ℤ, (p:ℤ)^(n+1) ∣ splitQuad x := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hr
    refine ⟨x.val, ?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [splitQuad, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow,
      Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] using hx
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    have hxp : (p:ℤ) ∣ splitQuad x :=
      dvd_trans (dvd_pow (dvd_refl _) (Nat.succ_ne_zero n)) hx
    have he : splitQuad (x:ZMod p) = 0 := by
      simpa only [splitQuad, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow,
        Int.cast_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hxp
    have hu : (10*(x:ZMod p)+5) ≠ 0 := by
      intro h
      have hw := split_derivative (x:ZMod p)
      rw [h, he, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hw
      exact prime_five_ne h5 hw.symm
    let y : ℤ := ((10*(x:ZMod p)+5)⁻¹).val
    have hy : (p:ℤ) ∣ 1 - y*(10*x+5) + 5*y^2*splitQuad x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hg := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hxp
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_ofNat,
        Int.cast_pow, hg, y, Int.cast_natCast, ZMod.natCast_zmod_val, inv_mul_cancel₀ hu,
        mul_zero, sub_self, add_zero]
    refine ⟨x - y * splitQuad x, ?_⟩
    rw [pow_succ]
    convert mul_dvd_mul hx hy using 1
    unfold splitQuad
    ring

private theorem five_zmod_root {m : ℕ} (h5 : ¬25 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → ¬(p%5=2 ∨ p%5=3)) :
    ∃ x : ZMod m, 5 * splitQuad x = 0 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | h0 => exact (h5 (dvd_zero _)).elim
  | h1 => exact ⟨0,Subsingleton.elim _ _⟩
  | hp p n hp hn =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    by_cases h : p = 5
    · subst p
      have hk : k = 0 := by
        by_contra! h
        exact h5 (pow_dvd_pow 5 (by omega : 2 ≤ k+1))
      subst k
      rw [pow_one]
      exact ⟨0,by decide⟩
    letI : Fact p.Prime := ⟨hp⟩
    have hh := hg p hp (dvd_pow (dvd_refl p) (Nat.succ_ne_zero k))
    have h2 : p ≠ 2 := by rintro rfl; exact hh (by decide)
    obtain ⟨x,hx⟩ := split_power h (split_prime h2 h hh) k
    refine ⟨x, ?_⟩
    rw [← Nat.cast_pow] at hx
    have he : splitQuad (x:ZMod (p^(k+1))) = 0 := by
      simpa only [splitQuad, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow,
        Int.cast_one] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
    rw [he,mul_zero]
  | h a b _ _ hab iha ihb =>
    obtain ⟨x,hx⟩ := iha (fun hd => h5 (dvd_mul_of_dvd_left hd b))
      (fun p hp hd => hg p hp (dvd_mul_of_dvd_left hd b))
    obtain ⟨y,hy⟩ := ihb (fun hd => h5 (dvd_mul_of_dvd_right hd a))
      (fun p hp hd => hg p hp (dvd_mul_of_dvd_right hd a))
    let e := ZMod.chineseRemainder hab
    obtain ⟨z,hz⟩ := e.surjective (x,y)
    refine ⟨z, e.injective ?_⟩
    simp only [splitQuad,map_mul,map_ofNat,map_one,map_add,map_pow,map_zero,hz]
    exact Prod.ext hx hy

/-- The exceptional factor five occurs at most once. Each remaining prime
splits in the quadratic field of discriminant five. -/
theorem five_root {m : ℕ} (hm : 2 ≤ m) (h5 : ¬25 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → ¬(p%5=2 ∨ p%5=3)) :
    ∃ l : ℕ, (m:ℤ) ∣ 5*(5*(l:ℤ)^2 + 5*(l:ℤ) + 1) := by
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨x,hx⟩ := five_zmod_root h5 hg
  refine ⟨x.val, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [splitQuad, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow,
    Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] using hx

end TongWorld.ArithmeticCuts
