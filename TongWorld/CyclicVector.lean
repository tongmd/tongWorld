import TongWorld.RelationDet
import Mathlib.Algebra.GeomSum

/-! # Lifting periodicity through an integral cyclic vector -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I A : Type*} [Fintype I] [DecidableEq I] [CommRing A]
    (ρ : A →+* Matrix I I ℤ) (χ : A →+* ℤ) (w e : I → ℤ)
    (hinj : ∀ a, ρ a = 0 → χ a = 0 → a = 0)
    (hr : ∀ a, ρ a *ᵥ w = χ a • w)
    {u : ℤ} (hu : u ≠ 0) (hspan : ∀ v : I → ℤ, ∃ a, ρ a *ᵥ e = u • v)

include hinj hr hu hspan in
/-- If the orbit of e spans a nonzero multiple of the whole lattice,
the value on e determines each element of the commutative ring. -/
theorem cyclic_vector_injective (hw : ∃ j, w j ≠ 0) {a : A}
    (h : ρ a *ᵥ e = 0) : a = 0 := by
  have hzero (v : I → ℤ) : ρ a *ᵥ v = 0 := by
    obtain ⟨b,hb⟩ := hspan v
    have he : u • (ρ a *ᵥ v) = 0 := by
      rw [← mulVec_smul,← hb,mulVec_mulVec,← map_mul,mul_comm a b,
        map_mul,← mulVec_mulVec,h,mulVec_zero]
    funext i
    exact (mul_eq_zero.mp (congrFun he i : u * (ρ a *ᵥ v) i = 0)).resolve_left hu
  refine hinj a (Matrix.ext_of_mulVec_single fun i => by rw [hzero,zero_mulVec]) ?_
  obtain ⟨j,hj⟩ := hw
  have hy := hzero w
  rw [hr] at hy
  exact (mul_eq_zero.mp (congrFun hy j : χ a * w j = 0)).resolve_right hj

include hinj hr hu hspan in
/-- Entrywise divisibility at e lifts to divisibility in the ring after
multiplication by u. The quotient still has character zero. -/
theorem cyclic_vector_lift (hw : ∃ j, w j ≠ 0) {m : ℕ} (hm : 0 < m) {a : A}
    (ha : χ a = 0) (hd : ∀ j, (m:ℤ) ∣ (ρ a *ᵥ e) j) :
    ∃ b : A, (u:A)*a = (m:A)*b ∧ χ b = 0 := by
  choose v hv using hd
  have hv' : ρ a *ᵥ e = (m:ℤ) • v := funext hv
  obtain ⟨b,hb⟩ := hspan v
  have he : (u:A)*a = (m:A)*b := by
    apply sub_eq_zero.mp
    apply cyclic_vector_injective ρ χ w e hinj hr hu hspan hw
    rw [map_sub,map_mul,map_mul,map_intCast,map_natCast,sub_mulVec,
      ← mulVec_mulVec,← mulVec_mulVec,Matrix.intCast_mulVec,Matrix.natCast_mulVec,
      Int.cast_id,hv',hb,smul_comm,sub_self]
  refine ⟨b,he,?_⟩
  have hz := congrArg χ he
  rw [map_mul,map_mul,map_natCast,ha,mul_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (by positivity)

variable {J : Type*} [Fintype J] [DecidableEq J]

include hinj hr hu hspan in
/-- Each cyclic period contributes its own factor to the character
of an annihilator, even when the periods share primes. -/
theorem periodic_annihilator (hw : ∃ j, w j ≠ 0) {m : ℕ} (hm : 0 < m)
    (X : J → A) (n : J → ℕ) (hx : ∀ i, χ (X i) = 1)
    (hgen : ∀ a : A, ∃ b : J → A, a - (χ a : A) = ∑ i, b i * (X i - 1))
    (hd : ∀ i j, (m:ℤ) ∣ (ρ (X i ^ n i - 1) *ᵥ e) j) :
    ∃ η t : A, (∀ a : A, a * η = (χ a : A) * η) ∧
      η = (u:A)^Fintype.card J * (∏ i, ∑ k ∈ Finset.range (n i), X i ^ k) + (m:A)*t ∧
      (↑(∏ i, Nat.gcd (n i) m) : ℤ) ∣ χ η := by
  let S (i : J) := ∑ k ∈ Finset.range (n i), X i ^ k
  have hs (i) : χ (S i) = n i := by simp [S,map_sum,hx]
  have hrow (i : J) : ∃ b : J → A, (u:A)*S i*(X i - 1) = (m:A) * ∑ j, b j*(X j-1) := by
    have hz : χ (X i ^ n i - 1) = 0 := by simp [hx]
    obtain ⟨a,ha,he⟩ := cyclic_vector_lift ρ χ w e hinj hr hu hspan hw hm hz (hd i)
    obtain ⟨b,hb⟩ := hgen a
    rw [he,Int.cast_zero,sub_zero] at hb
    exact ⟨b,by rw [mul_assoc,show S i * (X i - 1) = _ from geom_sum_mul (X i) (n i),ha,hb]⟩
  choose C hC using hrow
  obtain ⟨η,t,he,hη,hdη⟩ := relation_det χ n m u (fun i => X i-1) S (Matrix.of C) hs hC
  refine ⟨η,t,fun a => ?_,hη,hdη⟩
  obtain ⟨b,hb⟩ := hgen a
  rw [← sub_eq_zero,← sub_mul,hb,Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc,he i,mul_zero]

end TongWorld.ArithmeticCuts
