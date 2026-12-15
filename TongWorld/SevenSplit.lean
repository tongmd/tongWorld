import TongWorld.SevenFactors
import TongWorld.SevenOps

/-! # Complementary cubic and quartic factors of the seven-cycle operator -/

namespace TongWorld.ArithmeticCuts

private def gaussPoly {K : Type*} [CommRing K] (x : K) := x^2 + x + 2

/-- The Gaussian period of the three quadratic residues modulo seven. -/
private theorem gauss_period {K : Type*} [Field K] (z : K)
    (hne : z ≠ 1) (h7 : z^7 = 1) : gaussPoly (z + z^2 + z^4) = 0 := by
  have h : (z-1)*gaussPoly (z + z^2 + z^4) = (z*(z-1)+2)*(z^7-1) := by
    unfold gaussPoly
    ring
  rw [h7, sub_self, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- For p congruent to two or four the period belongs to the prime field,
including in characteristic two. -/
private theorem gauss_prime {p : ℕ} [Fact p.Prime] (hg : p%7 = 2 ∨ p%7 = 4) :
    ∃ x : ℤ, (p : ℤ) ∣ gaussPoly x := by
  let K := GaloisField p 3
  letI : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hd : 7 ∣ Nat.card Kˣ := by
    rw [Nat.card_units, GaloisField.card p 3 (by decide)]
    have hp : 1 ≤ p := (Fact.out : p.Prime).pos
    apply (Nat.modEq_iff_dvd' (one_le_pow₀ hp : 1 ≤ p^3)).mp
    change 1%7 = p^3%7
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
  have hfix : (z+z^2+z^4)^p = z+z^2+z^4 := by
    rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, pow_eq_pow_mod p h7,
      pow_eq_pow_mod (2*p) h7, pow_eq_pow_mod (4*p) h7, Nat.mul_mod 2 p, Nat.mul_mod 4 p]
    rcases hg with h|h <;> rw [h] <;> norm_num <;> ring
  obtain ⟨x,hx⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr hfix)
  refine ⟨x, (CharP.intCast_eq_zero_iff K p _).mp ?_⟩
  simpa only [gaussPoly, Int.cast_pow, Int.cast_add, Int.cast_ofNat, hx] using
    gauss_period z hne h7

private theorem gauss_power {p : ℕ} [Fact p.Prime] (hg : p%7 = 2 ∨ p%7 = 4) (n : ℕ) :
    ∃ x : ℤ, (p : ℤ)^(n+1) ∣ gaussPoly x := by
  induction n with
  | zero => simpa only [zero_add, pow_one] using gauss_prime hg
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    have hv : (p:ℤ) ∣ gaussPoly x := (dvd_pow (dvd_refl _) n.succ_ne_zero).trans hx
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hv
    have hu : 2*(x:ZMod p)+1 ≠ 0 := by
      have h7 : (7:ZMod p) ≠ 0 := by
        have hn : ¬ p ∣ 7 := fun h => (show p ≠ 7 by omega)
          ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_seven).mp h)
        simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_zmod_eq_zero_iff_dvd 7 p).mp hn
      intro h
      apply h7
      simp only [gaussPoly, Int.cast_pow, Int.cast_add, Int.cast_ofNat] at he
      linear_combination 4*he - (2*(x:ZMod p)+1)*h
    let y : ℤ := ((2*(x:ZMod p)+1)⁻¹).val
    have hy : (p:ℤ) ∣ 1 - y*(2*x+1) + y^2*gaussPoly x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_ofNat,
        Int.cast_pow, he, y, Int.cast_natCast, ZMod.natCast_zmod_val, inv_mul_cancel₀ hu,
        mul_zero, sub_self, add_zero]
    refine ⟨x - y*gaussPoly x, ?_⟩
    rw [pow_succ]
    convert mul_dvd_mul hx hy using 1
    unfold gaussPoly
    ring

private def SevenPair (m : ℕ) : Prop :=
  ∃ a b u v w : ℤ, ∀ k, (m:ℤ) ∣ sevenC a b (-1) (sevenQ u v w 1 (cycleSpike 7)) k

/-- Multiply the second of the two conjugate Gaussian cubics by X−1. -/
private lemma seven_gauss_pair {m : ℕ} {x : ℤ} (hx : (m : ℤ) ∣ gaussPoly x) : SevenPair m := by
  refine ⟨-x, -1-x, x, -1, -1-x, fun k => ?_⟩
  have hp : cycleSpike 7 (k+7) = cycleSpike 7 k := by
    simp only [cycleSpike, Nat.cast_add, ZMod.natCast_self, add_zero]
  have he : sevenC (-x) (-1-x) (-1) (sevenQ x (-1) (-1-x) 1 (cycleSpike 7)) k =
      gaussPoly x * (cycleSpike 7 (k+2) + cycleSpike 7 (k+3) -
        cycleSpike 7 (k+4) - cycleSpike 7 (k+5)) := by
    simp only [sevenC, sevenQ, gaussPoly, Nat.add_assoc, Nat.reduceAdd, hp]
    ring
  rw [he]
  exact dvd_mul_of_dvd_left hx _

/-- In the real cubic case the two quadratic factors give the quartic. -/
private lemma seven_real_pair {m : ℕ} (hm : 2 ≤ m) (h7 : ¬ 49 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 7 → p%7 = 1 ∨ p%7 = 6) : SevenPair m := by
  obtain ⟨a,b,c,_,_,_,_,_,_,h⟩ := seven_factors hm h7 hg
  refine ⟨-((c:ℤ)+1), (c:ℤ)+1, -(a:ℤ)-b, (a:ℤ)*b+2, -(a:ℤ)-b, fun k => ?_⟩
  convert h k using 1
  simp only [sevenC, sevenQ, seqQuad, seqCube, Nat.add_assoc, Nat.reduceAdd]
  ring

private lemma seven_crt {m n : ℕ} (h : Nat.Coprime m n) (x y : ℤ) :
    ∃ z : ℤ, (z : ZMod m) = x ∧ (z : ZMod n) = y := by
  let e := ZMod.chineseRemainder h
  obtain ⟨v,hv⟩ := e.surjective ((x : ZMod m), (y : ZMod n))
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective v
  rw [map_intCast] at hv
  exact ⟨z, congrArg Prod.fst hv, congrArg Prod.snd hv⟩

private lemma seven_pair_mul {m n : ℕ} (h : Nat.Coprime m n)
    (hm : SevenPair m) (hn : SevenPair n) : SevenPair (m*n) := by
  obtain ⟨a,b,u,v,w,h₁⟩ := hm
  obtain ⟨a',b',u',v',w',h₂⟩ := hn
  obtain ⟨A,ha,ha'⟩ := seven_crt h a a'
  obtain ⟨B,hb,hb'⟩ := seven_crt h b b'
  obtain ⟨U,hu,hu'⟩ := seven_crt h u u'
  obtain ⟨V,hv,hv'⟩ := seven_crt h v v'
  obtain ⟨W,hw,hw'⟩ := seven_crt h w w'
  refine ⟨A,B,U,V,W,fun k => ?_⟩
  rw [Nat.cast_mul]
  apply h.isCoprime.mul_dvd
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [sevenC, sevenQ, Int.cast_add, Int.cast_mul, ha, hb, hu, hv, hw] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (h₁ k)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [sevenC, sevenQ, Int.cast_add, Int.cast_mul, ha', hb', hu', hv', hw'] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr (h₂ k)

private lemma seven_pair {m : ℕ} (hm : 2 ≤ m) (h7 : ¬ 49 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 7 → ¬(p%7 = 3 ∨ p%7 = 5)) : SevenPair m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => omega
  | hp p n hp hn =>
    by_cases hs : p%7 = 2 ∨ p%7 = 4
    · letI : Fact p.Prime := ⟨hp⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      obtain ⟨x,hx⟩ := gauss_power hs k
      rw [← Nat.cast_pow] at hx
      exact seven_gauss_pair hx
    · refine seven_real_pair hm h7 ?_
      intro q hq hd hq7
      have he : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hz : p%7 ≠ 0 := by
        rw [Ne, ← Nat.dvd_iff_mod_eq_zero]
        exact fun h => hq7 ((Nat.prime_dvd_prime_iff_eq Nat.prime_seven hp).mp h).symm
      have := hg p hp hd hq7
      omega
  | h a b ha hb hab iha ihb =>
    exact seven_pair_mul hab
      (iha ha (fun h => h7 (dvd_mul_of_dvd_left h b))
        (fun p hp hd => hg p hp (dvd_mul_of_dvd_left hd b)))
      (ihb hb (fun h => h7 (dvd_mul_of_dvd_right h a))
        (fun p hp hd => hg p hp (dvd_mul_of_dvd_right hd a)))

/-- A complementary pair of monic recurrences on the seven-cycle.
The quartic has constant coefficient one at every local factor and after gluing. -/
theorem seven_split {m : ℕ} (hm : 2 ≤ m) (h7 : ¬ 49 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 7 → ¬(p%7 = 3 ∨ p%7 = 5)) :
    ∃ a b c u v w : ℤ, ∀ k, (m:ℤ) ∣ sevenC a b c (sevenQ u v w 1 (cycleSpike 7)) k := by
  obtain ⟨a,b,u,v,w,h⟩ := seven_pair hm h7 hg
  exact ⟨a,b,-1,u,v,w,h⟩

end TongWorld.ArithmeticCuts
