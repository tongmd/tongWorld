import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Simultaneous monic lifts with disjoint auxiliary roots -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- Lift only the coefficients below the leading term by CRT. -/
theorem window_monic_crt {m n d : ℕ} [Nontrivial (ZMod m)] (hc : Nat.Coprime m n)
    (P : (ZMod m)[X]) (Q : (ZMod n)[X])
    (hp : P.Monic) (hp' : P.natDegree = d)
    (hq : Q.Monic) (hq' : Q.natDegree = d) :
    ∃ F : ℤ[X], F.Monic ∧ F.natDegree = d ∧
      F.map (Int.castRingHom (ZMod m)) = P ∧ F.map (Int.castRingHom (ZMod n)) = Q := by
  have hl (i : ℕ) : ∃ a : ℤ, (a : ZMod m) = P.coeff i ∧ (a : ZMod n) = Q.coeff i := by
    let e := ZMod.chineseRemainder hc
    obtain ⟨x,hx⟩ := e.surjective (P.coeff i,Q.coeff i)
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast] at hx
    exact ⟨z,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  choose a ha hb using hl
  let F : ℤ[X] := X^d + ∑ i ∈ Finset.range d, C (a i)*X^i
  have hF : F.Monic := monic_X_pow_add (by
    rw [← Fin.sum_univ_eq_sum_range]
    exact degree_sum_fin_lt _)
  have hpF : F.map (Int.castRingHom (ZMod m)) = P := by
    simp only [F,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sum,
      Polynomial.map_mul,map_C,Int.coe_castRingHom,ha]
    exact (hp' ▸ hp.as_sum).symm
  have hqF : F.map (Int.castRingHom (ZMod n)) = Q := by
    simp only [F,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sum,
      Polynomial.map_mul,map_C,Int.coe_castRingHom,hb]
    exact (hq' ▸ hq.as_sum).symm
  refine ⟨F,hF,?_,hpF,hqF⟩
  rw [← hF.natDegree_map (Int.castRingHom (ZMod m)),hpF,hp']

theorem window_restrict {a b : ℕ} (hd : a ∣ b) {F G : ℤ[X]}
    (h : F.map (Int.castRingHom (ZMod b)) = G.map (Int.castRingHom (ZMod b))) :
    F.map (Int.castRingHom (ZMod a)) = G.map (Int.castRingHom (ZMod a)) := by
  ext i
  have hi := congrArg (fun f : (ZMod b)[X] => f.coeff i) h
  simp only [coeff_map,Int.coe_castRingHom] at hi ⊢
  simpa only [map_intCast] using congrArg (ZMod.castHom hd (ZMod a)) hi

/-- Reduction to X^L+p modulo p² suffices for Eisenstein at p. -/
private theorem window_eisenstein {p L : ℕ} (hp : p.Prime) (hL : 0 < L)
    (F : ℤ[X]) (hf : F.Monic) (hd : F.natDegree = L)
    (he : F.map (Int.castRingHom (ZMod (p^2))) = X^L + C (p:ZMod (p^2))) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hl (i : ℕ) (hi : i < L) :
      (F.coeff i : ZMod (p^2)) = if i = 0 then (p:ZMod (p^2)) else 0 := by
    have hh := congrArg (fun P : (ZMod (p^2))[X] => P.coeff i) he
    simpa only [coeff_map,Int.coe_castRingHom,coeff_add,coeff_X_pow,coeff_C,
      if_neg hi.ne,zero_add] using hh
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).mp
  refine irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hpi.ne_zero).mpr hpi) ?_ ?_ ?_ ?_ hf.isPrimitive
  · rw [hf.leadingCoeff,Ideal.mem_span_singleton]
    exact hpi.not_dvd_one
  · intro i hi
    rw [coe_lt_degree,hd] at hi
    rw [Ideal.mem_span_singleton,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrArg (ZMod.castHom (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) (ZMod p))
      (hl i hi)
    simp only [map_intCast,apply_ite,map_natCast,map_zero,ZMod.natCast_self,ite_self] at h
    exact h
  · rwa [← natDegree_pos_iff_degree_pos,hd]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,← Nat.cast_pow,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd,hl 0 hL,if_pos rfl,
      ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt hp.pos
      (by simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : (1:ℕ) < 2))

/-- The first lift is irreducible over the rationals. At an auxiliary
prime q it splits completely with simple nonzero roots, while the
second lift reduces to a pure power of X. -/
theorem window_lift {m L R : ℕ} (hm : 2 ≤ m) (hL : 0 < L)
    (P₀ Q₀ : Polynomial (ZMod m)) (hp : P₀.Monic) (hpL : P₀.natDegree=L)
    (hq : Q₀.Monic) (hqR : Q₀.natDegree=R) :
    ∃ (q : ℕ) (P Q : ℤ[X]) (a : Fin L → ZMod q),
      q.Prime ∧ Nat.Coprime m q ∧ P.Monic ∧ P.natDegree=L ∧
      Irreducible (P.map (Int.castRingHom ℚ)) ∧ Q.Monic ∧ Q.natDegree=R ∧
      P.map (Int.castRingHom (ZMod m)) = P₀ ∧ Q.map (Int.castRingHom (ZMod m)) = Q₀ ∧
      Function.Injective a ∧ P.map (Int.castRingHom (ZMod q)) = ∏ i, (X-C (a i)) ∧
      Q.map (Int.castRingHom (ZMod q)) = X^R ∧ (∀ i, a i ≠ 0) := by
  obtain ⟨q,hqsize,hqprime⟩ := Nat.exists_infinite_primes (max m L + 1)
  have hmq : Nat.Coprime m q :=
    (hqprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  letI : Fact (1 < m) := ⟨hm⟩
  letI : Fact (1 < q) := ⟨hqprime.one_lt⟩
  letI : NeZero q := ⟨hqprime.ne_zero⟩
  let a (i : Fin L) : ZMod q := ((i.val+1 : ℕ):ZMod q)
  have ha (i : Fin L) : (a i).val = i.val+1 := ZMod.val_natCast_of_lt (by omega)
  have hinj : Function.Injective a := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel ((ha i).symm.trans ((congrArg ZMod.val h).trans (ha j))))
  have ha0 (i : Fin L) : a i ≠ 0 := by
    intro h
    have hi := ha i
    rw [h,ZMod.val_zero] at hi
    omega
  obtain ⟨Q,hQ,hQR,hQm,hQq⟩ := window_monic_crt hmq Q₀ (X^R) hq hqR
    (monic_X_pow R) (natDegree_X_pow R)
  obtain ⟨F,hF,hFL,hFm,hFq⟩ := window_monic_crt hmq P₀ _ hp hpL
    (monic_prod_X_sub_C a Finset.univ) (by simp)
  obtain ⟨p,hpsize,hpprime⟩ := Nat.exists_infinite_primes (m*q+1)
  have hmp : Nat.Coprime (m*q) (p^2) :=
    ((hpprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Nat.mul_pos (by omega : 0 < m) hqprime.pos) hpsize)).symm).pow_right 2
  letI : Fact (1 < p^2) := ⟨one_lt_pow₀ hpprime.one_lt (by decide)⟩
  letI : Fact (1 < m*q) := ⟨lt_of_lt_of_le hm (Nat.le_mul_of_pos_right _ hqprime.pos)⟩
  let f := Int.castRingHom (ZMod (m*q))
  obtain ⟨P,hP,hPL,hPF,hPe⟩ := window_monic_crt hmp (F.map f) _ (hF.map f)
    ((hF.natDegree_map f).trans hFL) (monic_X_pow_add_C (p:ZMod (p^2)) hL.ne')
    natDegree_X_pow_add_C
  exact ⟨q,P,Q,a,hqprime,hmq,hP,hPL,window_eisenstein hpprime hL P hP hPL hPe,
    hQ,hQR,(window_restrict (dvd_mul_right m q) hPF).trans hFm,hQm,hinj,
    (window_restrict (dvd_mul_left q m) hPF).trans hFq,hQq,ha0⟩

end TongWorld.ArithmeticCuts
