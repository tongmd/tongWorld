import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Ring

/-! # Integral Bézout identities with a controlled denominator -/

namespace TongWorld.ArithmeticCuts

open Polynomial

/-- An inverse modulo q in a finite algebra can be scaled to an exact
multiple of 1 by a scalar still congruent to 1 modulo q. -/
private theorem window_nakayama {A : Type*} [CommRing A] [Module.Finite ℤ A]
    (q : ℤ) (x u w : A) (h : x * u + (q:A) * w = 1) :
    ∃ z : ℤ, q ∣ z - 1 ∧ x ∣ (z:A) := by
  let N : Submodule ℤ A := LinearMap.range (LinearMap.mul ℤ A x)
  let I : Ideal ℤ := Ideal.span {q}
  have htop : (⊤ : Submodule ℤ A) ≤ N ⊔ I • (⊤ : Submodule ℤ A) := by
    intro y _
    refine Submodule.mem_sup.mpr ⟨x*(u*y), ⟨u*y,rfl⟩, q • (w*y),
      Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton q)) (Submodule.mem_top), ?_⟩
    rw [zsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← add_mul,h,one_mul]
  obtain ⟨z,hz,hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl htop
  have hz' : z • (1:A) ∈ N :=
    hle (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  rw [zsmul_eq_mul, mul_one] at hz'
  obtain ⟨y,hy⟩ := hz'
  exact ⟨z,Ideal.mem_span_singleton.mp hz,y,hy.symm⟩

/-- Lift a modular Bézout relation across the monic quotient. -/
private theorem window_lift {q : ℕ} (P Q : ℤ[X]) (hp : P.Monic)
    (hc : IsCoprime (P.map (Int.castRingHom (ZMod q))) (Q.map (Int.castRingHom (ZMod q)))) :
    ∃ (z : ℤ) (U V : ℤ[X]), (q:ℤ) ∣ z-1 ∧ Q*U = C z + P*V := by
  let f := Int.castRingHom (ZMod q)
  obtain ⟨A,B,h⟩ := hc
  have hsurj : Function.Surjective (Polynomial.map f) :=
    Polynomial.map_surjective f ZMod.intCast_surjective
  obtain ⟨V,rfl⟩ := hsurj A
  obtain ⟨U,rfl⟩ := hsurj B
  have hdiv : C (q:ℤ) ∣ 1 - (V*P + U*Q) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have he : (1 - (V*P+U*Q)).map f = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_mul,h,sub_self]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f _ = 0
    rw [← coeff_map,he,coeff_zero]
  obtain ⟨W,hW⟩ := hdiv
  letI : Module.Finite ℤ (AdjoinRoot P) := hp.finite_adjoinRoot
  let φ := AdjoinRoot.mk P
  have he : φ Q * φ U + ((q:ℤ) : AdjoinRoot P) * φ W = 1 := by
    have h' := congrArg φ hW
    rw [map_sub,map_one,map_add,map_mul,map_mul,map_mul,AdjoinRoot.mk_self,
      mul_zero,zero_add,AdjoinRoot.mk_C] at h'
    change 1 - φ U * φ Q = ((q:ℤ) : AdjoinRoot P) * φ W at h'
    rw [mul_comm (φ Q), ← h', add_sub_cancel]
  obtain ⟨z,hz,Y,hY⟩ := window_nakayama (q:ℤ) _ _ _ he
  obtain ⟨U',rfl⟩ := AdjoinRoot.mk_surjective Y
  have hd : P ∣ Q*U' - C z := by
    rw [← AdjoinRoot.mk_eq_mk,map_mul,AdjoinRoot.mk_C]
    exact hY.symm
  obtain ⟨V',hV⟩ := hd
  exact ⟨z,U',V',hz,(sub_eq_iff_eq_add'.mp hV)⟩

/-- The reductions have disjoint roots, so the integral Bézout scalar
can be chosen positive and prime to the characteristic. -/
theorem window_bezout {q L R : ℕ} [Fact q.Prime] (P Q : ℤ[X]) (a : Fin L → ZMod q)
    (hp : P.Monic) (hpL : P.natDegree=L) (hq : Q.Monic) (hqR : Q.natDegree=R)
    (h1 : P.map (Int.castRingHom (ZMod q)) = ∏ i, (X-C (a i)))
    (h2 : Q.map (Int.castRingHom (ZMod q)) = X^R) (ha : ∀ i, a i ≠ 0) :
    ∃ (d : ℕ) (U V : ℤ[X]), 0<d ∧ Nat.Coprime d q ∧ Q*U = C (d:ℤ) + P*V := by
  subst L
  rw [← (hq.natDegree_map (Int.castRingHom (ZMod q))).trans hqR] at h2
  have hc : IsCoprime (P.map (Int.castRingHom (ZMod q))) (Q.map (Int.castRingHom (ZMod q))) := by
    rw [h1,h2]
    apply IsCoprime.pow_right
    apply IsCoprime.prod_left
    intro i _
    simpa using isCoprime_X_sub_C_of_isUnit_sub (a := a i) (b := 0)
      ((sub_zero (a i)).symm ▸ (ha i).isUnit)
  obtain ⟨z,U,V,hz,h⟩ := window_lift P Q hp hc
  have h1' : (z : ZMod q) = 1 := by
    apply sub_eq_zero.mp
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
  have hz' : z ≠ 0 := by
    intro h0
    simp [h0] at h1'
  have he : (↑(z.natAbs^2:ℕ) : ℤ) = z^2 := by rw [Nat.cast_pow,Int.natCast_natAbs,sq_abs]
  refine ⟨z.natAbs^2,U*C z,V*C z,pow_pos (Int.natAbs_pos.mpr hz') _,?_,?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ← Int.cast_natCast,he,Int.cast_pow,h1',one_pow]
    exact isUnit_one
  · rw [he,map_pow,← mul_assoc,h]
    ring

/-- Clear only the inverse over the rationals. Monic division brings the
divisibility by P back to the integers without another denominator. -/
private theorem window_scalar (P Y : ℤ[X]) (hp : P.Monic)
    (hc : IsCoprime (P.map (Int.castRingHom ℚ)) (Y.map (Int.castRingHom ℚ))) :
    ∃ (z : ℤ) (U V : ℤ[X]), z ≠ 0 ∧ Y*U = C z + P*V := by
  let f := Int.castRingHom ℚ
  obtain ⟨A,B,h⟩ := hc
  let U := IsLocalization.integerNormalization (nonZeroDivisors ℤ) B
  obtain ⟨z,hz⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) B
  have hU : U.map f = C (f z) * B := by
    rw [zsmul_eq_mul] at hz
    rw [show f z = ((z:ℤ):ℚ) from rfl,map_intCast]
    exact hz
  have hd : P ∣ Y*U - C (z:ℤ) := by
    apply (map_dvd_map f Int.cast_injective hp).mp
    rw [Polynomial.map_sub, Polynomial.map_mul, hU, map_C]
    refine ⟨-(C (f z))*A, ?_⟩
    change A*P.map f + B*Y.map f = 1 at h
    calc
      _ = C (f z) * (B*Y.map f - 1) := by ring
      _ = C (f z) * (-(A*P.map f)) := by
        rw [← h]
        ring
      _ = _ := by ring
  obtain ⟨V,hV⟩ := hd
  exact ⟨z,U,V,nonZeroDivisors.coe_ne_zero z,sub_eq_iff_eq_add'.mp hV⟩

/-- Invert any nonzero element of degree less than the irreducible
modulus, clearing one positive integer and reducing the inverse. -/
theorem window_clear {L : ℕ} (P Y : ℤ[X]) (hp : P.Monic) (hpL : P.natDegree=L)
    (hi : Irreducible (P.map (Int.castRingHom ℚ))) (hy : Y.natDegree < L) (hne : Y ≠ 0) :
    ∃ (d : ℕ) (U V : ℤ[X]), 0 < d ∧ U.natDegree < L ∧ Y*U = C (d:ℤ) + P*V := by
  have hc := hi.coprime_iff_not_dvd.mpr (mt
    (map_dvd_map (Int.castRingHom ℚ) Int.cast_injective hp).mp
    (hp.not_dvd_of_natDegree_lt hne (hpL.symm ▸ hy)))
  obtain ⟨z,U,V,hz,h⟩ := window_scalar P Y hp hc
  have hp' : P ≠ 1 := by
    intro h'
    rw [h',natDegree_one] at hpL
    omega
  refine ⟨z.natAbs^2,(U*C z) %ₘ P,V*C z - Y*((U*C z) /ₘ P),
    pow_pos (Int.natAbs_pos.mpr hz) _,?_,?_⟩
  · rw [← hpL]
    exact natDegree_modByMonic_lt _ hp hp'
  · rw [modByMonic_eq_sub_mul_div _ hp,Nat.cast_pow,Int.natCast_natAbs,sq_abs,map_pow,
      mul_sub,← mul_assoc,h]
    ring

end TongWorld.ArithmeticCuts
