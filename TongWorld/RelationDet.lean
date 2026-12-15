import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-! # An annihilator from integral relations over a commutative ring -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {J A : Type*} [Fintype J] [DecidableEq J] [CommRing A]

/-- A scalar multiple of a matrix does not change the determinant
modulo the scalar, even when the scalar is a zero divisor. -/
private theorem det_sub_smul_dvd (D C : Matrix J J A) (a : A) :
    a ∣ (D - a • C).det - D.det := by
  let K := Ideal.span ({a} : Set A)
  let π := Ideal.Quotient.mk K
  have hz : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have he : π.mapMatrix (D - a • C) = π.mapMatrix D := by
    ext i j
    change π (D i j - a * C i j) = π (D i j)
    rw [map_sub,map_mul,hz,zero_mul,sub_zero]
  have hd : π (D - a • C).det = π D.det := by
    rw [RingHom.map_det,RingHom.map_det,he]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hd)

/-- The relation matrix kills X. Its determinant annihilates each coordinate,
and after applying χ each column supplies its own common divisor. -/
theorem relation_det (χ : A →+* ℤ) (n : J → ℕ) (m : ℕ) (u : ℤ)
    (X S : J → A) (C : Matrix J J A)
    (hs : ∀ i, χ (S i) = (n i:ℤ))
    (hr : ∀ i, (u:A) * S i * X i = (m:A) * ∑ j, C i j * X j) :
    ∃ η t : A, (∀ i, X i * η = 0) ∧
      η = (u:A)^Fintype.card J * (∏ i, S i) + (m:A)*t ∧
      (↑(∏ i, Nat.gcd (n i) m) : ℤ) ∣ χ η := by
  let D := Matrix.diagonal (fun i => (u:A) * S i)
  let B := D - (m:A) • C
  obtain ⟨t,ht⟩ := det_sub_smul_dvd D C (m:A)
  refine ⟨B.det,t,?_,?_,?_⟩
  · have hx : B *ᵥ X = 0 := by
      unfold B D
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,sub_eq_zero]
      funext i
      rw [Matrix.mulVec_diagonal]
      exact hr i
    have hz : B.det • X = 0 := by
      have h := congrArg (fun v => B.adjugate *ᵥ v) hx
      dsimp only at h
      rwa [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,
        Matrix.one_mulVec,Matrix.mulVec_zero] at h
    intro i
    rw [mul_comm]
    exact congrFun hz i
  · have hd : D.det = (u:A)^Fintype.card J * (∏ i, S i) := by
      simp only [D,Matrix.det_diagonal,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    rw [← hd,add_comm]
    exact sub_eq_iff_eq_add.mp ht
  · rw [Nat.cast_prod,RingHom.map_det,Matrix.det_apply']
    refine Finset.dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    change (Nat.gcd (n i) m:ℤ) ∣ χ (D (σ i) i - (m:A) * C (σ i) i)
    rw [map_sub,map_mul,map_natCast]
    refine dvd_sub ?_ (dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
    unfold D
    by_cases hi : σ i = i
    · rw [hi,Matrix.diagonal_apply_eq,map_mul,hs]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _
    · rw [Matrix.diagonal_apply,if_neg hi,map_zero]
      exact dvd_zero _

end TongWorld.ArithmeticCuts
