import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-! # The denominator of a complementary factorization

The formal derivative of a factorization of the period gives a Bézout
scalar equal to the period. If the remaining modulus after division by
the required scalar is nilpotent, this identity lifts to the larger grid.
-/

namespace TongWorld.ArithmeticCuts

open Polynomial

private theorem derivative_period {A : Type*} [CommRing A] (n : ℕ) :
    X * derivative (X^n - 1 : A[X]) - C (n:A)*(X^n-1) = C (n:A) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [map_sub,derivative_one,sub_zero,derivative_X_pow,Nat.add_sub_cancel,pow_succ]
    ring

/-- The Euler derivative applied to an exact factorization, with no
separability assumption on either factor. -/
private theorem derivative_scalar {m n : ℕ} (P Q : ℤ[X])
    (h : (P*Q).map (Int.castRingHom (ZMod m)) = X^n - 1) :
    ∃ U V : ℤ[X], (Q*U + P*V).map (Int.castRingHom (ZMod m)) = C (n : ZMod m) := by
  refine ⟨X*derivative P-C (n:ℤ)*P,X*derivative Q,?_⟩
  rw [show Q*(X*derivative P-C (n:ℤ)*P) + P*(X*derivative Q) =
      X * derivative (P*Q) - C (n:ℤ)*(P*Q) by rw [derivative_mul]; ring,
    Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,← derivative_map,h,
    map_C,map_X,_root_.map_natCast,derivative_period]

/-- Upgrade an integral combination congruent to d·u modulo m=d·w.
The factor u remains invertible after perturbation by a multiple of w. -/
theorem derivative_upgrade {m d u w : ℕ} (hm : m=d*w) (hu : Nat.Coprime u (m*d))
    (hw : ∃ k : ℕ, m*d ∣ w^k) (P Q U V : ℤ[X])
    (h : (Q*U + P*V).map (Int.castRingHom (ZMod m)) = C (↑(d*u:ℕ) : ZMod m)) :
    ∃ U' V' : ℤ[X], (Q*U' + P*V').map (Int.castRingHom (ZMod (m*d))) =
      C (d : ZMod (m*d)) := by
  have hd : C (m:ℤ) ∣ Q*U+P*V - C (↑(d*u:ℕ):ℤ) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod m) _ = 0
    rw [← coeff_map,Polynomial.map_sub,h,map_C]
    simp only [Int.coe_castRingHom,Int.cast_natCast,sub_self,coeff_zero]
  obtain ⟨F,hF⟩ := hd
  have he : Q*U+P*V = C (d:ℤ) * (C (u:ℤ) + C (w:ℤ)*F) := by
    rw [sub_eq_iff_eq_add.mp hF,hm,Nat.cast_mul,Nat.cast_mul,map_mul,map_mul]
    ring
  let φ := Int.castRingHom (ZMod (m*d))
  have hnil : IsNilpotent (C (w:ZMod (m*d)) * F.map φ) := by
    obtain ⟨k,hk⟩ := hw
    refine ⟨k,?_⟩
    rw [mul_pow,← map_pow,← Nat.cast_pow,(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hk,
      C_0,zero_mul]
  have hc : IsUnit (C (u:ZMod (m*d))) :=
    ((ZMod.isUnit_iff_coprime _ _).mpr hu).map C
  obtain ⟨T,hT⟩ := (hnil.isUnit_add_left_of_commute hc (Commute.all _ _)).exists_right_inv
  obtain ⟨W,rfl⟩ := Polynomial.map_surjective φ ZMod.intCast_surjective T
  refine ⟨U*W,V*W,?_⟩
  rw [← mul_assoc,← mul_assoc,← add_mul,he,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_add,Polynomial.map_mul,map_C,map_C,map_C]
  simp only [Int.coe_castRingHom,Int.cast_natCast]
  rw [mul_assoc,hT,mul_one]

/-- At a prime with v_p(n)=a<b the period factorization modulo p^b
gives a Bézout scalar of p-adic order a modulo p^(b+a). -/
theorem derivative_cover {p a b n : ℕ} (_hp : p.Prime) (hab : a < b)
    (hn : ∃ u, n=p^a*u ∧ Nat.Coprime u p) (P Q : ℤ[X])
    (h : (P*Q).map (Int.castRingHom (ZMod (p^b))) = X^n - 1) :
    ∃ U V : ℤ[X], (Q*U + P*V).map (Int.castRingHom (ZMod (p^b*p^a))) =
      C (↑(p^a:ℕ) : ZMod (p^b*p^a)) := by
  obtain ⟨u,rfl,hu⟩ := hn
  obtain ⟨U,V,hUV⟩ := derivative_scalar P Q h
  refine derivative_upgrade (w:=p^(b-a)) ?_
    (Nat.coprime_mul_iff_right.mpr ⟨hu.pow_right b,hu.pow_right a⟩) ?_ P Q U V hUV
  · rw [← pow_add,Nat.add_sub_of_le hab.le]
  · refine ⟨b+a,?_⟩
    rw [← pow_add]
    exact pow_dvd_pow_of_dvd (dvd_pow_self p (by omega)) _

end TongWorld.ArithmeticCuts
