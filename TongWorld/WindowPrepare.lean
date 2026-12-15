import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Nilpotent

/-! # Monic preparation over a prime power

The perturbations of a fixed monic lift form a finite set. Taking the
remainder on division by a perturbed lift permutes that set.
-/

namespace TongWorld.ArithmeticCuts

open Polynomial

variable {S K : Type*} [CommRing S] [Field K]

private theorem prepare_unit (φ : S →+* K) (hs : Function.Surjective φ)
    (hnil : ∀ x, φ x = 0 → IsNilpotent x) (U : S[X]) (h : IsUnit (U.map φ)) :
    IsUnit U := by
  obtain ⟨v,hv⟩ := h.exists_right_inv
  obtain ⟨V,rfl⟩ := Polynomial.map_surjective φ hs v
  have hz : (U*V-1).map φ = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,hv,sub_self]
  have hn : IsNilpotent (U*V-1) := by
    apply Polynomial.isNilpotent_iff.mpr
    intro i
    apply hnil
    rw [← coeff_map,hz,coeff_zero]
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem prepare_lift [Nontrivial S] [Finite S] (φ : S →+* K)
    (hs : Function.Surjective φ) (hnil : ∀ x, φ x = 0 → IsNilpotent x)
    (F : S[X]) (hne : F.map φ ≠ 0) :
    ∃ A U : S[X], A.Monic ∧ A.natDegree = (F.map φ).natDegree ∧ IsUnit U ∧ F = A*U := by
  let b := (F.map φ).leadingCoeff
  let H := F.map φ * C b⁻¹
  have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hm : H.Monic := monic_mul_leadingCoeff_inv hne
  have he : F.map φ = H * C b := by
    unfold H
    rw [mul_assoc,← C_mul,inv_mul_cancel₀ hb,C_1,mul_one]
  have hlift : H ∈ lifts φ := (mem_lifts H).mpr (Polynomial.map_surjective φ hs H)
  obtain ⟨P,hP,dP,hp⟩ := lifts_and_degree_eq_and_monic hlift hm
  let V := {v : S[X] // v.degree < P.degree ∧ v.map φ = 0}
  letI : Finite V := by
    apply Finite.of_injective (fun v : V => fun i : Fin P.natDegree => v.val.coeff i.val)
    intro v w heq
    apply Subtype.ext
    ext i
    by_cases hi : i < P.natDegree
    · exact congrFun heq ⟨i,hi⟩
    have hle : P.degree ≤ i := by
      rw [degree_eq_natDegree hp.ne_zero]
      exact WithBot.coe_le_coe.mpr (le_of_not_gt hi)
    rw [coeff_eq_zero_of_degree_lt (v.property.1.trans_le hle),
      coeff_eq_zero_of_degree_lt (w.property.1.trans_le hle)]
  let A := fun v : V => P + v.val
  have ha (v : V) : (A v).Monic := hp.add_of_left v.property.1
  have da (v : V) : (A v).degree = P.degree := degree_add_eq_left_of_degree_lt v.property.1
  have ma (v : V) : (A v).map φ = H := by
    unfold A
    rw [Polynomial.map_add,hP,v.property.2,add_zero]
  have hu (v : V) : IsUnit (F /ₘ A v) := by
    apply prepare_unit φ hs hnil
    rw [map_divByMonic φ (ha v),ma,he,mul_divByMonic_cancel_left _ hm]
    exact isUnit_C.mpr hb.isUnit
  let G : V → V := fun v => ⟨F %ₘ A v, (degree_modByMonic_lt F (ha v)).trans_eq (da v), by
    rw [map_modByMonic φ (ha v),ma,modByMonic_eq_zero_iff_dvd hm,he]
    exact dvd_mul_right _ _⟩
  have hinj : Function.Injective G := by
    intro v w hvw
    have eq : F %ₘ A v = F %ₘ A w := congrArg Subtype.val hvw
    have heq : A v * (F /ₘ A v) = A w * (F /ₘ A w) := by
      have ht := modByMonic_add_div F (ha v)
      rw [eq] at ht
      exact add_left_cancel (ht.trans (modByMonic_add_div F (ha w)).symm)
    have hd : A v ∣ A w := (hu w).dvd_mul_right.mp (heq ▸ dvd_mul_right _ _)
    have hdeg := natDegree_eq_of_degree_eq ((da w).trans (da v).symm)
    have hh := eq_of_monic_of_dvd_of_natDegree_le (ha v) (ha w) hd hdeg.le
    exact Subtype.ext (add_left_cancel hh.symm)
  have hz : (0 : S[X]).degree < P.degree := by
    rw [degree_zero,degree_eq_natDegree hp.ne_zero]
    exact WithBot.bot_lt_coe _
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hinj (⟨0,hz,Polynomial.map_zero φ⟩ : V)
  have hzero : F %ₘ A v = 0 := congrArg Subtype.val hv
  refine ⟨_,_,ha v,?_,hu v,?_⟩
  · exact (natDegree_eq_of_degree_eq ((da v).trans dP)).trans (natDegree_mul_C (inv_ne_zero hb))
  · simpa only [hzero,zero_add] using (modByMonic_add_div F (ha v)).symm

/-- Over a prime power, every polynomial of nonzero reduction is a unit times
a monic polynomial whose degree is bounded by the original degree. -/
theorem window_prepare {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (F : Polynomial (ZMod (p^k)))
    (hne : F.map (ZMod.castHom (dvd_pow (dvd_refl p) hk.ne') (ZMod p)) ≠ 0) :
    ∃ A U : Polynomial (ZMod (p^k)), A.Monic ∧ A.natDegree ≤ F.natDegree ∧
      IsUnit U ∧ F = A*U := by
  let φ := ZMod.castHom (dvd_pow (dvd_refl p) hk.ne') (ZMod p)
  letI : Nontrivial (ZMod (p^k)) := (ZMod.ringHom_surjective φ).nontrivial
  have hnil (x : ZMod (p^k)) (hx : φ x = 0) : IsNilpotent x := by
    have hd : p ∣ x.val := by
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,← _root_.map_natCast φ,ZMod.natCast_zmod_val]
      exact hx
    refine ⟨k,?_⟩
    simpa only [Nat.cast_pow,ZMod.natCast_zmod_val] using
      (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (pow_dvd_pow_of_dvd hd k)
  obtain ⟨A,U,ha,da,hu,he⟩ := prepare_lift φ (ZMod.ringHom_surjective φ) hnil F hne
  exact ⟨A,U,ha,da.le.trans natDegree_map_le,hu,he⟩

end TongWorld.ArithmeticCuts
