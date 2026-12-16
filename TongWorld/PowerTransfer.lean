import TongWorld.WindowGlue

/-! # Monic window covers in coordinates centered at one -/

namespace TongWorld.ArithmeticCuts
open Polynomial

private theorem power_map_eq {m : ℕ} {F H : ℤ[X]} :
    C (m : ℤ) ∣ F - H ↔
      F.map (Int.castRingHom (ZMod m)) = H.map (Int.castRingHom (ZMod m)) := by
  rw [C_dvd_iff_dvd_coeff, ← sub_eq_zero, ← Polynomial.map_sub, Polynomial.ext_iff]
  apply forall_congr'
  intro i
  rw [coeff_map, coeff_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

/-- Translate a cover by one and lift the factors and the quotient to the integers. -/
theorem power_cover_int {n m L R : ℕ} (hm : 2 ≤ m) (hw : WindowCover n m L R) :
    ∃ A B G : ℤ[X], A.Monic ∧ A.natDegree = L ∧ B.Monic ∧ B.natDegree = R ∧
      C (m : ℤ) ∣ A * B - ((X + 1) ^ n - 1) * G := by
  letI : Fact (1 < m) := ⟨hm⟩
  let f := Int.castRingHom (ZMod m)
  have lift (P : (ZMod m)[X]) (hp : P.Monic) :
      ∃ A : ℤ[X], A.map f = P.comp (X + 1) ∧ A.natDegree = P.natDegree ∧ A.Monic := by
    have h : (P.comp (X + 1)).Monic := by simpa using hp.comp_X_add_C 1
    obtain ⟨A, he, hd, ha⟩ := lifts_and_natDegree_eq_and_monic
      ((mem_lifts _).mpr (Polynomial.map_surjective f ZMod.intCast_surjective _)) h
    refine ⟨A, he, hd.trans ?_, ha⟩
    have hm₁ : (X + 1 : (ZMod m)[X]).Monic := by simpa using monic_X_add_C (1 : ZMod m)
    have hd₁ : (X + 1 : (ZMod m)[X]).natDegree = 1 := by
      simpa using natDegree_X_add_C (1 : ZMod m)
    rw [natDegree_comp_eq_of_mul_ne_zero (by simp [hp.leadingCoeff, hm₁.leadingCoeff]),
      hd₁, mul_one]
  obtain ⟨P, Q, hp, dp, hq, dq, T, ht⟩ := hw
  obtain ⟨A, ea, da, ha⟩ := lift P hp
  obtain ⟨B, eb, db, hb⟩ := lift Q hq
  obtain ⟨G, eg⟩ := Polynomial.map_surjective f ZMod.intCast_surjective (T.comp (X + 1))
  refine ⟨A, B, G, ha, da.trans dp, hb, db.trans dq, power_map_eq.mpr ?_⟩
  change (A * B).map f = (((X + 1) ^ n - 1) * G).map f
  rw [Polynomial.map_mul, ea, eb, ← mul_comp, ht, mul_comp, sub_comp, pow_comp, X_comp,
    one_comp, Polynomial.map_mul, eg, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_add, map_X, Polynomial.map_one]

/-- Translate back by one and pad both factors to the permitted degrees. -/
theorem power_cover_of_int {n m L R : ℕ} (hm : 2 ≤ m) (A B : ℤ[X])
    (ha : A.Monic) (da : A.natDegree ≤ L) (hb : B.Monic) (db : B.natDegree ≤ R)
    (he : C (m : ℤ) ∣ A * B - ((X + 1) ^ n - 1)) : WindowCover n m L R := by
  letI : Fact (1 < m) := ⟨hm⟩
  let f := Int.castRingHom (ZMod m)
  have shift (P : ℤ[X]) (hp : P.Monic) :
      ((P.map f).comp (X - 1)).Monic ∧ ((P.map f).comp (X - 1)).natDegree ≤ P.natDegree := by
    refine ⟨by simpa using (hp.map f).comp_X_sub_C 1, natDegree_comp_le.trans ?_⟩
    have hd : (X - 1 : (ZMod m)[X]).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1 : ZMod m)
    rw [hd, mul_one, hp.natDegree_map]
  obtain ⟨ma, dA⟩ := shift A ha
  obtain ⟨mb, dB⟩ := shift B hb
  refine window_pad hm _ _ ma (dA.trans da) mb (dB.trans db) ?_
  have h : (A * B).map f = ((X + 1) ^ n - 1 : ℤ[X]).map f := power_map_eq.mp he
  rw [← mul_comp, ← Polynomial.map_mul, h, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_add, map_X, Polynomial.map_one, sub_comp, pow_comp, add_comp, X_comp,
    one_comp, sub_add_cancel]

end TongWorld.ArithmeticCuts
