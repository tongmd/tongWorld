import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Lifting a pair of complementary monic factors

For a finite ring mapping onto a field with nilpotent kernel, lifts of
two prescribed coprime monic factors multiply injectively. There are as
many pairs of lifts as lifts of the product, so multiplication is onto.
-/

namespace TongWorld.ArithmeticCuts

open Polynomial

variable {S K : Type*} [CommRing S] [Field K]

private theorem window_power_ext {L : ℕ} {A B : S[X]} (ha : A.Monic) (hb : B.Monic)
    (da : A.natDegree = L) (db : B.natDegree = L)
    (h : ∀ i : Fin L, A.coeff i.val = B.coeff i.val) : A = B := by
  apply (ext_iff_natDegree_le da.le db.le).mpr
  intro i hi
  rcases hi.eq_or_lt with he | hl
  · rw [he, ← da, ha.coeff_natDegree, da, ← db, hb.coeff_natDegree]
  exact h ⟨i,hl⟩

private theorem window_power_coprime (φ : S →+* K) (hs : Function.Surjective φ)
    (hnil : ∀ x, φ x = 0 → IsNilpotent x) (A B : S[X])
    (h : IsCoprime (A.map φ) (B.map φ)) : IsCoprime A B := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨U,rfl⟩ := Polynomial.map_surjective φ hs u
  obtain ⟨V,rfl⟩ := Polynomial.map_surjective φ hs v
  have hz : (U*A + V*B - 1).map φ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, h, sub_self]
  have hn : IsNilpotent (U*A + V*B - 1) := by
    apply Polynomial.isNilpotent_iff.mpr
    intro i
    apply hnil
    rw [← coeff_map, hz, coeff_zero]
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  obtain ⟨w,hw⟩ := hu.exists_left_inv
  exact ⟨w*U,w*V, by rw [mul_assoc,mul_assoc,← mul_add,hw]⟩

private theorem window_power_eq {A B : S[X]} (ha : A.Monic) (hb : B.Monic)
    (he : A.natDegree = B.natDegree) (hd : A ∣ B) : A = B := by
  obtain ⟨Q,rfl⟩ := hd
  have hq := ha.of_mul_monic_left hb
  rw [ha.natDegree_mul hq] at he
  have h0 : Q.natDegree = 0 := by omega
  have h1 := hq.coeff_natDegree
  rw [h0] at h1
  rw [eq_C_of_natDegree_eq_zero h0,h1,C_1,mul_one]

private theorem window_power_coordinates [Nontrivial S] (φ : S →+* K)
    (hs : Function.Surjective φ) (A : K[X]) (ha : A.Monic) :
    ∃ P : (Fin A.natDegree → {x : S // φ x = 0}) → S[X],
      Function.Injective P ∧ ∀ v, (P v).Monic ∧ (P v).natDegree = A.natDegree ∧
        (P v).map φ = A := by
  classical
  choose c hc using fun i : Fin A.natDegree => hs (A.coeff i.val)
  let f := fun (v : Fin A.natDegree → {x : S // φ x = 0}) i => c i + (v i).val
  let P := fun v => X^A.natDegree + ofFn A.natDegree (f v)
  refine ⟨P,?_,?_⟩
  · intro v w heq
    have h : f v = f w := injective_ofFn _ (add_left_cancel heq)
    exact funext fun i => Subtype.ext (add_left_cancel (congrFun h i))
  intro v
  have hp : (P v).Monic := monic_X_pow_add (ofFn_degree_lt _)
  have dp : (P v).natDegree = A.natDegree := by
    apply natDegree_eq_of_degree_eq_some
    unfold P
    rw [degree_add_eq_left_of_degree_lt,degree_X_pow]
    rw [degree_X_pow]
    exact ofFn_degree_lt _
  refine ⟨hp,dp,window_power_ext (hp.map φ) ha ((hp.natDegree_map φ).trans dp) rfl ?_⟩
  intro i
  simp only [P, coeff_map, coeff_add, coeff_X_pow, if_neg i.isLt.ne,
    ofFn_coeff_eq_val_of_lt _ i.isLt, zero_add, f, _root_.map_add, hc, (v i).property, add_zero]

private theorem window_power_lift [Nontrivial S] [Finite S]
    (φ : S →+* K) (hs : Function.Surjective φ) (hnil : ∀ x, φ x = 0 → IsNilpotent x)
    (A B : K[X]) (ha : A.Monic) (hb : B.Monic) (hc : IsCoprime A B)
    (T : S[X]) (ht : T.Monic) (he : T.map φ = A * B) :
    ∃ P Q : S[X], P.Monic ∧ P.natDegree = A.natDegree ∧ Q.Monic ∧
      Q.natDegree = B.natDegree ∧ P*Q = T := by
  classical
  obtain ⟨P,ip,hp⟩ := window_power_coordinates φ hs A ha
  obtain ⟨Q,iq,hq⟩ := window_power_coordinates φ hs B hb
  let V := {x : S // φ x = 0}
  let W := (Fin A.natDegree → V) × (Fin B.natDegree → V)
  let F := fun v : W => P v.1 * Q v.2
  have hT : T.natDegree = A.natDegree + B.natDegree := by
    rw [← ht.natDegree_map φ,he,ha.natDegree_mul hb]
  have hF (v : W) : (F v).Monic := (hp v.1).1.mul (hq v.2).1
  have dF (v : W) : (F v).natDegree = T.natDegree := by
    unfold F
    rw [(hp v.1).1.natDegree_mul (hq v.2).1,(hp v.1).2.1,(hq v.2).2.1,hT]
  have mF (v : W) : (F v).map φ = T.map φ := by
    unfold F
    rw [Polynomial.map_mul,(hp v.1).2.2,(hq v.2).2.2,he]
  let G : W → (Fin T.natDegree → V) := fun v i =>
    ⟨(F v).coeff i.val - T.coeff i.val,by
      rw [_root_.map_sub,← coeff_map,← coeff_map,mF,sub_self]⟩
  have hinj : Function.Injective G := by
    intro v w heq
    have hfw : P v.1 * Q v.2 = P w.1 * Q w.2 := by
      apply window_power_ext (hF v) (hF w) (dF v) (dF w)
      intro i
      exact sub_left_inj.mp (show (F v).coeff i.val - T.coeff i.val =
        (F w).coeff i.val - T.coeff i.val from congrArg Subtype.val (congrFun heq i))
    have hpq : IsCoprime (P v.1) (Q w.2) := by
      apply window_power_coprime φ hs hnil
      rw [(hp v.1).2.2,(hq w.2).2.2]
      exact hc
    have hqp : IsCoprime (Q v.2) (P w.1) := by
      apply window_power_coprime φ hs hnil
      rw [(hq v.2).2.2,(hp w.1).2.2]
      exact hc.symm
    apply Prod.ext
    · apply ip
      apply window_power_eq (hp v.1).1 (hp w.1).1 ((hp v.1).2.1.trans (hp w.1).2.1.symm)
      exact hpq.dvd_of_dvd_mul_right (hfw ▸ dvd_mul_right _ _)
    · apply iq
      apply window_power_eq (hq v.2).1 (hq w.2).1 ((hq v.2).2.1.trans (hq w.2).2.1.symm)
      exact hqp.dvd_of_dvd_mul_left (hfw ▸ dvd_mul_left _ _)
  letI : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card W = Fintype.card (Fin T.natDegree → V) := by
    simp only [W,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hT,pow_add]
  have hsur := ((Fintype.bijective_iff_injective_and_card G).mpr ⟨hinj,hcard⟩).2
  obtain ⟨v,hv⟩ := hsur (fun _ => ⟨0,_root_.map_zero φ⟩)
  refine ⟨_,_,(hp v.1).1,(hp v.1).2.1,(hq v.2).1,(hq v.2).2.1,?_⟩
  apply window_power_ext (hF v) ht (dF v) rfl
  intro i
  exact sub_eq_zero.mp (congrArg Subtype.val (congrFun hv i))

/-- Complementary monic factors of the separable cycle polynomial modulo a prime
lift to factors of the same degrees modulo every positive power of that prime. -/
theorem window_power {p k n : ℕ} [Fact p.Prime] (hk : 0 < k) (hn : 0 < n)
    (hne : ¬ p ∣ n) (A B : Polynomial (ZMod p)) (ha : A.Monic) (hb : B.Monic)
    (he : A*B = X^n-1) :
    ∃ P Q : Polynomial (ZMod (p^k)), P.Monic ∧ P.natDegree = A.natDegree ∧
      Q.Monic ∧ Q.natDegree = B.natDegree ∧ P*Q = X^n-1 := by
  let φ := ZMod.castHom (dvd_pow (dvd_refl p) hk.ne') (ZMod p)
  letI : Nontrivial (ZMod (p^k)) := (ZMod.ringHom_surjective φ).nontrivial
  have hnil (x : ZMod (p^k)) (hx : φ x = 0) : IsNilpotent x := by
    have hd : p ∣ x.val := by
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,← _root_.map_natCast φ,ZMod.natCast_zmod_val]
      exact hx
    refine ⟨k,?_⟩
    simpa only [Nat.cast_pow,ZMod.natCast_zmod_val] using
      (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (pow_dvd_pow_of_dvd hd k)
  have hc : IsCoprime A B := by
    apply Separable.isCoprime
    rw [he]
    simpa only [C_1] using separable_X_pow_sub_C' p n (1 : ZMod p) hne one_ne_zero
  apply window_power_lift φ (ZMod.ringHom_surjective φ) hnil A B ha hb hc
  · simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod (p^k)) hn.ne'
  · rw [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,he]

end TongWorld.ArithmeticCuts
