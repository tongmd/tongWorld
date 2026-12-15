import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Lifting a simple linear splitting to a prime power

For prescribed distinct residue roots, the coefficients below the leading
term determine all the lifted roots. This gives a permutation of a finite
power of the reduction kernel.
-/

namespace TongWorld.ArithmeticCuts

open Polynomial

variable {L : ℕ} {S : Type*} [CommRing S] [Nontrivial S]

private theorem window_degree (b : Fin L → S) (s : Finset (Fin L)) :
    (∏ i ∈ s, (X-C (b i))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (b i))]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]

private theorem window_ext (b : Fin L → S) {Q : S[X]} (hQ : Q.Monic)
    (hd : Q.natDegree = L)
    (h : ∀ i : Fin L, (∏ j, (X-C (b j))).coeff i.val = Q.coeff i.val) :
    (∏ j, (X-C (b j))) = Q := by
  have hb : (∏ j, (X-C (b j))).natDegree = L := by
    rw [window_degree,Finset.card_univ,Fintype.card_fin]
  apply (ext_iff_natDegree_le hb.le hd.le).mpr
  intro i hi
  rcases hi.eq_or_lt with he | hl
  · have h1 := (monic_prod_X_sub_C b Finset.univ).coeff_natDegree
    have h2 := hQ.coeff_natDegree
    rw [hb] at h1
    rw [hd] at h2
    rw [he,h1,h2]
  exact h ⟨i,hl⟩

omit [Nontrivial S] in
private theorem window_injective (a b : Fin L → S)
    (hu : ∀ i j, i ≠ j → IsUnit (a i - b j))
    (h : (∏ i, (X-C (a i))) = ∏ i, (X-C (b i))) : a = b := by
  funext i
  have hd : X-C (a i) ∣ ∏ j, (X-C (b j)) :=
    h ▸ Finset.dvd_prod_of_mem (fun j => X-C (a j)) (Finset.mem_univ i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hd
  have hc : IsCoprime (X-C (a i)) (∏ j ∈ Finset.univ.erase i, (X-C (b j))) :=
    IsCoprime.prod_right fun j hj =>
      isCoprime_X_sub_C_of_isUnit_sub (hu i j (Finset.mem_erase.mp hj).1.symm)
  have he := dvd_iff_isRoot.mp (hc.dvd_of_dvd_mul_right hd)
  simpa only [IsRoot.def,eval_sub,eval_X,eval_C,sub_eq_zero] using he

private theorem window_lift [Finite S] {K : Type*} [Field K]
    (φ : S →+* K) (hs : Function.Surjective φ) (hu : ∀ x, φ x ≠ 0 → IsUnit x)
    (P : S[X]) (hP : P.Monic) (hL : P.natDegree = L)
    (a : Fin L → K) (ha : Function.Injective a)
    (h : P.map φ = ∏ i, (X-C (a i))) :
    ∃ b : Fin L → S, P = ∏ i, (X-C (b i)) := by
  choose A hA using fun i => hs (a i)
  let V := {v : Fin L → S // ∀ i, φ (v i) = 0}
  let F (v : V) (i : Fin L) := A i + v.val i
  have hF (v : V) (i : Fin L) : φ (F v i) = a i := by
    unfold F
    rw [map_add,hA,v.property,add_zero]
  let T := fun v => ∏ i, (X-C (F v i))
  have hT (v : V) : (T v).map φ = P.map φ := by
    simp only [T,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,hF,h]
  let G : V → V := fun v => ⟨fun i => (T v).coeff i.val - P.coeff i.val,by
    intro i
    rw [map_sub,← coeff_map,← coeff_map,hT,sub_self]⟩
  have hinj : Function.Injective G := by
    intro v w heq
    have hh : T v = T w := by
      apply window_ext (F v) (monic_prod_X_sub_C (F w) Finset.univ)
      · rw [window_degree,Finset.card_univ,Fintype.card_fin]
      · intro i
        exact sub_left_inj.mp (show (T v).coeff i.val - P.coeff i.val =
          (T w).coeff i.val - P.coeff i.val from congrArg (fun t : V => t.val i) heq)
    have hunit (i j : Fin L) (hne : i ≠ j) : IsUnit (F v i - F w j) := by
      apply hu
      rw [map_sub,hF,hF]
      exact sub_ne_zero.mpr (ha.ne hne)
    have he := window_injective (F v) (F w) hunit hh
    exact Subtype.ext (funext fun i => add_left_cancel (congrFun he i))
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hinj (⟨fun _ => 0,fun _ => map_zero φ⟩ : V)
  exact ⟨F v,(window_ext (F v) hP hL fun i =>
    sub_eq_zero.mp (congrArg (fun t : V => t.val i) hv)).symm⟩

/-- A monic integer polynomial splitting into distinct linear factors
modulo q splits into linear factors modulo every positive power of q. -/
theorem window_hensel {L q : ℕ} [Fact q.Prime] (P : ℤ[X]) (hP : P.Monic)
    (hL : P.natDegree = L) (a : Fin L → ZMod q) (ha : Function.Injective a)
    (h : P.map (Int.castRingHom (ZMod q)) = ∏ i, (X-C (a i))) (k : ℕ) (hk : 0 < k) :
    ∃ b : Fin L → ZMod (q^k), P.map (Int.castRingHom (ZMod (q^k))) =
      ∏ i, (X-C (b i)) := by
  let φ := ZMod.castHom (dvd_pow (dvd_refl q) hk.ne') (ZMod q)
  letI : Nontrivial (ZMod (q^k)) := (ZMod.ringHom_surjective φ).nontrivial
  have hu (x : ZMod (q^k)) (hx : φ x ≠ 0) : IsUnit x := by
    have hd : ¬ q ∣ x.val := by
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,← _root_.map_natCast φ,ZMod.natCast_zmod_val]
      exact hx
    have hc := (Fact.out : q.Prime).coprime_iff_not_dvd.mpr hd
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime x.val (q^k)).mpr (hc.symm.pow_right k)
  refine window_lift φ (ZMod.ringHom_surjective φ) hu _ (hP.map _)
    ((hP.natDegree_map _).trans hL) a ha ?_
  rw [Polynomial.map_map,
    RingHom.ext_int (φ.comp (Int.castRingHom (ZMod (q^k)))) (Int.castRingHom (ZMod q))]
  exact h

/-- Any prescribed number of the lifted roots gives a monic factor of
that degree. This includes both empty and full selections. -/
theorem window_factor {L q : ℕ} [Fact q.Prime] (P : ℤ[X]) (hP : P.Monic)
    (hL : P.natDegree = L) (a : Fin L → ZMod q) (ha : Function.Injective a)
    (h : P.map (Int.castRingHom (ZMod q)) = ∏ i, (X-C (a i))) (k : ℕ) (hk : 0 < k)
    (R : ℕ) (hr : R ≤ L) :
    ∃ H G : Polynomial (ZMod (q^k)), H.Monic ∧ H.natDegree = R ∧
      G.Monic ∧ G.natDegree = L-R ∧ P.map (Int.castRingHom (ZMod (q^k))) = H*G := by
  letI : Fact (1 < q^k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : q.Prime).one_lt⟩
  obtain ⟨b,hb⟩ := window_hensel P hP hL a ha h k hk
  let s := Finset.univ.map (Fin.castLEEmb hr)
  have hs : s.card = R := by rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  refine ⟨_,_,monic_prod_X_sub_C b s,?_,monic_prod_X_sub_C b sᶜ,?_,?_⟩
  · rw [window_degree,hs]
  · rw [window_degree,Finset.card_compl,Fintype.card_fin,hs]
  · rw [Finset.prod_mul_prod_compl,hb]

end TongWorld.ArithmeticCuts
