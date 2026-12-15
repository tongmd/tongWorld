import TongWorld.OddHensel
import TongWorld.OddPrimeFactors
import Mathlib.Data.Nat.Factorization.Induction

/-! # Reciprocal quadratic factors for a composite correction modulus -/

namespace TongWorld.ArithmeticCuts

open Polynomial

variable {r : ℕ}

/-- A split factorization lifts to all powers of a prime different
from the length of the cycle. -/
private theorem odd_unramified {p k : ℕ} [Fact p.Prime] (hn : (2*r+1).Prime)
    (hne : p ≠ 2*r+1) (h : p^2 ≡ 1 [MOD 2*r+1]) (hk : 0 < k) :
    ∃ a : Fin r → ZMod (p^k), (X^(2*r+1)-1 : Polynomial (ZMod (p^k))) =
      (X-1) * ∏ i, (X^2 - C (a i)*X + 1) := by
  obtain ⟨a,ha⟩ := odd_prime_factors hn h
  let φ := ZMod.castHom (dvd_pow (dvd_refl p) hk.ne') (ZMod p)
  letI : Nontrivial (ZMod (p^k)) := (ZMod.ringHom_surjective φ).nontrivial
  have hu (x : ZMod (p^k)) (hx : φ x ≠ 0) : IsUnit x := by
    have hd : ¬ p ∣ x.val := by
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,← _root_.map_natCast φ,ZMod.natCast_zmod_val]
      exact hx
    have hc : Nat.Coprime p x.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime x.val (p^k)).mpr (hc.symm.pow_right k)
  have hn' : ((2*r+1 : ℕ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq Fact.out hn).mp hd)
  obtain ⟨b,_,hb⟩ := odd_hensel φ (ZMod.ringHom_surjective φ) hu a hn' ha
  exact ⟨b,hb⟩

/-- In the ramified characteristic all the quadratic factors coincide. -/
private theorem odd_ramified (hn : (2*r+1).Prime) :
    ∃ a : Fin r → ZMod (2*r+1), (X^(2*r+1)-1 : Polynomial (ZMod (2*r+1))) =
      (X-1) * ∏ i, (X^2 - C (a i)*X + 1) := by
  letI : Fact (2*r+1).Prime := ⟨hn⟩
  refine ⟨fun _ => 2,?_⟩
  have he : (X^2-C 2*X+1 : Polynomial (ZMod (2*r+1))) = (X-1)^2 := by
    rw [_root_.map_ofNat]
    ring
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,he,← pow_mul,← pow_succ',
    sub_pow_char,one_pow]

private theorem odd_crt {m n : ℕ} (hmn : m.Coprime n) (a : Fin r → ZMod m)
    (b : Fin r → ZMod n)
    (ha : (X^(2*r+1)-1 : Polynomial (ZMod m)) = (X-1) * ∏ i, (X^2 - C (a i)*X + 1))
    (hb : (X^(2*r+1)-1 : Polynomial (ZMod n)) = (X-1) * ∏ i, (X^2 - C (b i)*X + 1)) :
    ∃ c : Fin r → ZMod (m*n), (X^(2*r+1)-1 : Polynomial (ZMod (m*n))) =
      (X-1) * ∏ i, (X^2 - C (c i)*X + 1) := by
  let e := ZMod.chineseRemainder hmn
  let f := (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom
  let g := (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom
  let c := fun i => e.symm (a i,b i)
  have hf (i : Fin r) : f (c i) = a i := congrArg Prod.fst (e.apply_symm_apply _)
  have hg (i : Fin r) : g (c i) = b i := congrArg Prod.snd (e.apply_symm_apply _)
  have inj (P Q : Polynomial (ZMod (m*n))) (h : P.map f = Q.map f)
      (h' : P.map g = Q.map g) : P = Q := by
    ext j
    apply e.injective
    have hj := congrArg (fun p => coeff p j) h
    have hj' := congrArg (fun p => coeff p j) h'
    simp only [coeff_map] at hj hj'
    exact Prod.ext hj hj'
  refine ⟨c,inj _ _ ?_ ?_⟩
  · simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_one,Polynomial.map_prod,map_X,map_C,hf]
    exact ha
  · simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_one,Polynomial.map_prod,map_X,map_C,hg]
    exact hb

/-- The reciprocal quadratic factorization exists simultaneously modulo
all prime powers in m, allowing one factor of the prime cycle length. -/
theorem odd_factors {r m : ℕ} (hn : (2*r+1).Prime) (hm : 2 ≤ m)
    (hsq : ¬ (2*r+1)^2 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2*r+1 → p^2 ≡ 1 [MOD 2*r+1]) :
    ∃ a : Fin r → ZMod m, (X^(2*r+1)-1 : Polynomial (ZMod m)) =
      (X-1) * ∏ i, (X^2 - C (a i)*X + 1) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => omega
  | hp p k hp hk =>
    by_cases h : p = 2*r+1
    · subst p
      have he : k = 1 := by
        by_contra hne
        exact hsq (pow_dvd_pow _ (by omega : 2 ≤ k))
      rw [he,pow_one]
      exact odd_ramified hn
    letI : Fact p.Prime := ⟨hp⟩
    exact odd_unramified hn h (hg p hp (dvd_pow (dvd_refl p) hk.ne') h) hk
  | h a b ha hb hab iha ihb =>
    obtain ⟨x,hx⟩ := iha ha (fun hd => hsq (dvd_mul_of_dvd_left hd b))
      (fun p hp hd => hg p hp (dvd_mul_of_dvd_left hd b))
    obtain ⟨y,hy⟩ := ihb hb (fun hd => hsq (dvd_mul_of_dvd_right hd a))
      (fun p hp hd => hg p hp (dvd_mul_of_dvd_right hd a))
    exact odd_crt hab x y hx hy

end TongWorld.ArithmeticCuts
