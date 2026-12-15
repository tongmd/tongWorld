import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic

/-! # Monic covers of a cycle polynomial over composite moduli -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- The product can have greater degree than the period polynomial. -/
def WindowCover (n m L R : ℕ) : Prop :=
  ∃ P Q : Polynomial (ZMod m), P.Monic ∧ P.natDegree = L ∧
    Q.Monic ∧ Q.natDegree = R ∧ X^n - 1 ∣ P*Q

/-- Extra degrees on either side are available by multiplying by powers of X. -/
theorem window_pad_dvd {n m L R : ℕ} (hm : 2 ≤ m) (P Q : Polynomial (ZMod m))
    (hp : P.Monic) (hpl : P.natDegree ≤ L) (hq : Q.Monic) (hqr : Q.natDegree ≤ R)
    (h : X^n - 1 ∣ P*Q) : WindowCover n m L R := by
  letI : Fact (1 < m) := ⟨hm⟩
  refine ⟨_,_,hp.mul (monic_X_pow (L-P.natDegree)),?_,
    hq.mul (monic_X_pow (R-Q.natDegree)),?_,?_⟩
  · rw [hp.natDegree_mul (monic_X_pow _),natDegree_X_pow,Nat.add_sub_of_le hpl]
  · rw [hq.natDegree_mul (monic_X_pow _),natDegree_X_pow,Nat.add_sub_of_le hqr]
  · exact h.trans (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _))

/-- An exact factorization also admits padding. -/
theorem window_pad {n m L R : ℕ} (hm : 2 ≤ m) (P Q : Polynomial (ZMod m))
    (hp : P.Monic) (hpl : P.natDegree ≤ L) (hq : Q.Monic) (hqr : Q.natDegree ≤ R)
    (h : P*Q = X^n - 1) : WindowCover n m L R := by
  exact window_pad_dvd hm P Q hp hpl hq hqr h.symm.dvd

/-- If the two degrees add to the period, a monic cover is an exact factorization. -/
theorem window_cover_eq {n m L R : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (hLR : L+R = n)
    (h : WindowCover n m L R) :
    ∃ P Q : Polynomial (ZMod m), P.Monic ∧ P.natDegree = L ∧
      Q.Monic ∧ Q.natDegree = R ∧ P*Q = X^n - 1 := by
  letI : Fact (1 < m) := ⟨hm⟩
  obtain ⟨P,Q,hP,dP,hQ,dQ,hdiv⟩ := h
  have hmon : (X^n-1 : Polynomial (ZMod m)).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod m) hn.ne'
  refine ⟨P,Q,hP,dP,hQ,dQ,eq_of_monic_of_dvd_of_natDegree_le hmon
    (hP.mul hQ) hdiv ?_⟩
  rw [hP.natDegree_mul hQ,dP,dQ,hLR]
  simpa using (natDegree_X_pow_sub_C (r := (1 : ZMod m)) (n := n)).ge

/-- CRT lifts both monic factors and the unrestricted quotient of their
product by the cycle polynomial. -/
private theorem window_glue_pair {n a b L R : ℕ} (ha : 1 < a) (hab : Nat.Coprime a b)
    (h₁ : WindowCover n a L R) (h₂ : WindowCover n b L R) :
    WindowCover n (a*b) L R := by
  letI : Fact (1 < a) := ⟨ha⟩
  let e := ZMod.chineseRemainder hab
  let f := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
  let g := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
  have eq {x y : ZMod (a*b)} (hf : f x = f y) (hg : g x = g y) : x = y :=
    e.injective (Prod.ext hf hg)
  have lift (A : Polynomial (ZMod a)) (B : Polynomial (ZMod b)) :
      ∃ H : Polynomial (ZMod (a*b)), H.map f = A ∧ H.map g = B := by
    let d := max A.natDegree B.natDegree + 1
    let w (i : ℕ) := e.symm (A.coeff i,B.coeff i)
    have hf (i) : f (w i) = A.coeff i := congrArg Prod.fst (e.apply_symm_apply _)
    have hg (i) : g (w i) = B.coeff i := congrArg Prod.snd (e.apply_symm_apply _)
    refine ⟨∑ i ∈ Finset.range d, monomial i (w i),?_,?_⟩
    · simp only [Polynomial.map_sum,map_monomial,hf]
      exact (A.as_sum_range' d (by unfold d; omega)).symm
    · simp only [Polynomial.map_sum,map_monomial,hg]
      exact (B.as_sum_range' d (by unfold d; omega)).symm
  have lift_monic {d : ℕ} (A : Polynomial (ZMod a)) (B : Polynomial (ZMod b))
      (hA : A.Monic) (dA : A.natDegree = d) (hB : B.Monic) (dB : B.natDegree = d) :
      ∃ H : Polynomial (ZMod (a*b)), H.Monic ∧ H.natDegree = d ∧
        H.map f = A ∧ H.map g = B := by
    obtain ⟨H,hf,hg⟩ := lift A B
    have hd : H.natDegree ≤ d := by
      refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => eq ?_ ?_)
      · rw [← coeff_map,hf,coeff_eq_zero_of_natDegree_lt (dA.trans_lt hi),map_zero]
      · rw [← coeff_map,hg,coeff_eq_zero_of_natDegree_lt (dB.trans_lt hi),map_zero]
    have hH : H.Monic := by
      refine monic_of_natDegree_le_of_coeff_eq_one d hd (eq ?_ ?_)
      · rw [← coeff_map,hf,← dA,coeff_natDegree,hA.leadingCoeff,map_one]
      · rw [← coeff_map,hg,← dB,coeff_natDegree,hB.leadingCoeff,map_one]
    exact ⟨H,hH,by rw [← hH.natDegree_map f,hf,dA],hf,hg⟩
  obtain ⟨P,Q,hP,dP,hQ,dQ,U,hU⟩ := h₁
  obtain ⟨P',Q',hP',dP',hQ',dQ',U',hU'⟩ := h₂
  obtain ⟨F,hF,dF,hFp,hFp'⟩ := lift_monic P P' hP dP hP' dP'
  obtain ⟨G,hG,dG,hGq,hGq'⟩ := lift_monic Q Q' hQ dQ hQ' dQ'
  obtain ⟨W,hW,hW'⟩ := lift U U'
  refine ⟨F,G,hF,dF,hG,dG,W,?_⟩
  ext i
  apply eq
  · rw [← coeff_map,← coeff_map,Polynomial.map_mul,hFp,hGq,hU,
      Polynomial.map_mul,hW,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one]
  · rw [← coeff_map,← coeff_map,Polynomial.map_mul,hFp',hGq',hU',
      Polynomial.map_mul,hW',Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one]

/-- A fixed pair of degree budgets can be tested separately at every
prime power dividing the modulus. -/
theorem window_glue {n m L R : ℕ} (hm : 2 ≤ m)
    (h : ∀ p k : ℕ, p.Prime → 0 < k → p^k ∣ m → WindowCover n (p^k) L R) :
    WindowCover n m L R := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => omega
  | hp p k hp hk => exact h p k hp hk (dvd_refl _)
  | h a b ha hb hab iha ihb =>
    exact window_glue_pair ha hab
      (iha ha (fun p k hp hk hd => h p k hp hk (dvd_mul_of_dvd_left hd b)))
      (ihb hb (fun p k hp hk hd => h p k hp hk (dvd_mul_of_dvd_right hd a)))

end TongWorld.ArithmeticCuts
