import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Lifting reciprocal quadratic factors over a finite ring

The r interior coefficients in the lower half determine the whole
anti-reciprocal product. On lifts with prescribed, distinct residues
they determine each factor as well. The coefficient map on a finite
power of the reduction kernel is therefore a permutation.
-/

namespace TongWorld.ArithmeticCuts

open Polynomial

variable {R : Type*} [CommRing R] {r : ℕ}

private noncomputable def oddPair (a : R) : R[X] := X^2 - C a * X + 1

private noncomputable def oddProduct (a : Fin r → R) : R[X] :=
  (X-1) * ∏ i, oddPair (a i)

private theorem oddPair_degree [Nontrivial R] (a : R) : (oddPair a).natDegree = 2 := by
  have he : oddPair a = C 1 * X^2 + C (-a)*X + C 1 := by
    unfold oddPair
    rw [map_one,map_neg]
    ring
  rw [he]
  exact natDegree_quadratic one_ne_zero

private theorem oddPair_monic [Nontrivial R] (a : R) : (oddPair a).Monic := by
  rw [Monic.def,← coeff_natDegree,oddPair_degree]
  simp [oddPair,coeff_X_pow,coeff_mul_X,coeff_C,coeff_one]

private theorem oddPair_reflect (a : R) : reflect 2 (oddPair a) = oddPair a := by
  have h : reflect 2 (C a * X) = C a * X := by
    simpa only [revAt_le (by decide : 1 ≤ 2),Nat.reduceSub,pow_one] using
      (reflect_C_mul_X_pow 2 1 (c := a))
  rw [oddPair,reflect_add,reflect_sub,h,reflect_monomial,revAt_le le_rfl,
    Nat.sub_self,pow_zero,reflect_one]
  ring

private theorem odd_reflect_prod [Nontrivial R] (a : Fin r → R) (s : Finset (Fin r)) :
    (∏ i ∈ s, oddPair (a i)).natDegree ≤ 2*s.card ∧
      reflect (2*s.card) (∏ i ∈ s, oddPair (a i)) = ∏ i ∈ s, oddPair (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_not_mem hi,show 2*(s.card+1) =
      2 + 2*s.card by omega]
    have h := (oddPair_degree (a i)).le
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add h ih.1),by
      rw [reflect_mul _ _ h ih.1,oddPair_reflect,ih.2]⟩

private theorem odd_shape [Nontrivial R] (a : Fin r → R) :
    (oddProduct a).natDegree ≤ 2*r+1 ∧
      reflect (2*r+1) (oddProduct a) = -oddProduct a ∧ (oddProduct a).coeff 0 = -1 := by
  have h := odd_reflect_prod a Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at h
  have h1 : (X-1 : R[X]).natDegree ≤ 1 := by simpa using natDegree_X_sub_C_le (1:R)
  unfold oddProduct
  rw [Nat.add_comm (2*r) 1]
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h1 h.1),?_,?_⟩
  · rw [reflect_mul _ _ h1 h.1,h.2,reflect_sub,reflect_one_X,reflect_one,pow_one]
    ring
  · simp [coeff_zero_eq_eval_zero,eval_prod,oddPair]

private theorem odd_ext {P Q : R[X]}
    (hP : P.natDegree ≤ 2*r+1 ∧ reflect (2*r+1) P = -P ∧ P.coeff 0 = -1)
    (hQ : Q.natDegree ≤ 2*r+1 ∧ reflect (2*r+1) Q = -Q ∧ Q.coeff 0 = -1)
    (he : ∀ i : Fin r, P.coeff (i.val+1) = Q.coeff (i.val+1)) : P = Q := by
  have hlow (k : ℕ) (hk : k ≤ r) : P.coeff k = Q.coeff k := by
    cases k with
    | zero => rw [hP.2.2,hQ.2.2]
    | succ k => exact he ⟨k,hk⟩
  ext k
  by_cases hn : k ≤ 2*r+1
  · by_cases hk : k ≤ r
    · exact hlow k hk
    have ht := hlow (2*r+1-k) (by omega)
    rw [← revAt_le hn,← coeff_reflect,← coeff_reflect,hP.2.1,hQ.2.1,coeff_neg,
      coeff_neg,neg_inj] at ht
    exact ht
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp hn)),
      coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp hn))]

private theorem odd_target_shape (r : ℕ) :
    let P := (X^(2*r+1)-1 : R[X])
    P.natDegree ≤ 2*r+1 ∧ reflect (2*r+1) P = -P ∧ P.coeff 0 = -1 := by
  intro P
  unfold P
  refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) (by simp)),?_,?_⟩
  · rw [reflect_sub,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,reflect_one,neg_sub]
  · simp [coeff_X_pow]

/-- A unit difference of traces gives a Bézout identity between the
quadratics, even over a ring with zero divisors. -/
private theorem oddPair_coprime (a b : R) (h : IsUnit (b-a)) :
    IsCoprime (oddPair a) (oddPair b) := by
  obtain ⟨t,ht⟩ := h.exists_left_inv
  have he := congrArg (C : R →+* R[X]) ht
  rw [map_mul,map_sub,map_one] at he
  refine ⟨1 - (X-C a)*C t, (X-C a)*C t, ?_⟩
  unfold oddPair
  linear_combination -(X-C a)*X * he

private theorem odd_injective [Nontrivial R] (a b : Fin r → R)
    (hu : ∀ i j, i ≠ j → IsUnit (b j - a i)) (he : oddProduct a = oddProduct b) : a = b := by
  have hmon : (X - 1 : R[X]).Monic := by simpa using monic_X_sub_C (1:R)
  have h : (∏ i, oddPair (a i)) = ∏ i, oddPair (b i) := hmon.isRegular.left he
  funext i
  have hd : oddPair (a i) ∣ ∏ j, oddPair (b j) :=
    h ▸ Finset.dvd_prod_of_mem (fun j => oddPair (a j)) (Finset.mem_univ i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hd
  have hc : IsCoprime (oddPair (a i)) (∏ j ∈ Finset.univ.erase i, oddPair (b j)) :=
    IsCoprime.prod_right fun j hj => oddPair_coprime _ _ (hu i j (Finset.mem_erase.mp hj).1.symm)
  have hh := eq_of_monic_of_dvd_of_natDegree_le (oddPair_monic (a i)) (oddPair_monic (b i))
    (hc.dvd_of_dvd_mul_right hd) (by rw [oddPair_degree,oddPair_degree])
  have h1 := congrArg (fun P : R[X] => P.coeff 1) hh.symm
  simpa [oddPair,coeff_X_pow,coeff_mul_X,coeff_C,coeff_one] using h1

private theorem odd_distinct {K : Type*} [Field K] (a : Fin r → K)
    (hn : ((2*r+1 : ℕ):K) ≠ 0) (he : (X^(2*r+1)-1 : K[X]) = oddProduct a) :
    Function.Injective a := by
  have hs := (X_pow_sub_one_separable_iff.mpr hn).squarefree
  rw [he] at hs
  intro i j hij
  by_contra hne
  have hd : oddPair (a i) * oddPair (a i) ∣ oddProduct a := by
    apply dvd_mul_of_dvd_right _ (X-1)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_dvd_mul (dvd_refl _) ?_
    rw [hij]
    exact Finset.dvd_prod_of_mem (fun k => oddPair (a k))
      (Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ j⟩)
  have h0 := natDegree_eq_zero_of_isUnit (hs _ hd)
  rw [oddPair_degree] at h0
  contradiction

private theorem odd_target_coeff (i : Fin r) :
      (X^(2*r+1)-1 : R[X]).coeff (i.val+1) = 0 := by
    simp only [coeff_sub,coeff_X_pow,coeff_one,if_neg (by omega : i.val+1 ≠ 2*r+1),
      if_neg (by omega : i.val+1 ≠ 0),sub_zero]

/-- Lift all traces simultaneously over a finite ring whose elements
outside the reduction kernel are units. The ordering of the residue
factors is preserved. -/
theorem odd_hensel [Finite R] [Nontrivial R] {K : Type*} [Field K]
    (φ : R →+* K) (hs : Function.Surjective φ) (hu : ∀ x, φ x ≠ 0 → IsUnit x)
    (a : Fin r → K) (hn : ((2*r+1 : ℕ):K) ≠ 0)
    (he : (X^(2*r+1)-1 : K[X]) = (X-1) * ∏ i, (X^2 - C (a i)*X + 1)) :
    ∃ b : Fin r → R, (∀ i, φ (b i) = a i) ∧
      (X^(2*r+1)-1 : R[X]) = (X-1) * ∏ i, (X^2 - C (b i)*X + 1) := by
  have ha := odd_distinct a hn he
  choose A hA using fun i => hs (a i)
  let V := {v : Fin r → R // ∀ i, φ (v i) = 0}
  let F (v : V) (i : Fin r) := A i + v.val i
  have hF (v : V) (i : Fin r) : φ (F v i) = a i := by
    unfold F
    rw [map_add,hA,v.property,add_zero]
  have hm (v : V) : (oddProduct (F v)).map φ = X^(2*r+1)-1 := by
    simp only [oddProduct,oddPair,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
      Polynomial.map_prod,Polynomial.map_pow,map_X,map_C,Polynomial.map_one,hF]
    exact he.symm
  let G : V → V := fun v => ⟨fun i => (oddProduct (F v)).coeff (i.val+1),by
    intro i
    rw [← coeff_map,hm]
    exact odd_target_coeff i⟩
  have hinj : Function.Injective G := by
    intro v w h
    have hh : oddProduct (F v) = oddProduct (F w) :=
      odd_ext (odd_shape _) (odd_shape _) fun i => congrArg (fun t : V => t.val i) h
    have hunit (i j : Fin r) (hne : i ≠ j) : IsUnit (F w j - F v i) := by
      apply hu
      rw [map_sub,hF,hF]
      exact sub_ne_zero.mpr (ha.ne hne.symm)
    have heq := odd_injective (F v) (F w) hunit hh
    exact Subtype.ext (funext fun i => add_left_cancel (congrFun heq i))
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hinj (⟨fun _ => 0,fun _ => map_zero φ⟩ : V)
  refine ⟨F v,hF v,odd_ext (odd_target_shape r) (odd_shape (F v)) ?_⟩
  intro i
  rw [odd_target_coeff]
  exact (congrArg (fun t : V => t.val i) hv).symm

end TongWorld.ArithmeticCuts
