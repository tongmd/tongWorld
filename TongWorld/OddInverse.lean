import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-! # Integral inverses up to scale for reciprocal factors -/

namespace TongWorld.ArithmeticCuts
open Polynomial

noncomputable def oddQuad (a : ℤ) : ℤ[X] := X^2 - C a*X + 1

/-- An inverse modulo the reciprocal quadratic after multiplication
by a nonzero integer. The scale can later be squared to make it positive. -/
def OddInverse (b : ℤ) (P : ℤ[X]) : Prop :=
  ∃ (d : ℤ) (U V : ℤ[X]), d ≠ 0 ∧ P*U = C d + oddQuad b*V

private theorem odd_inv_diff {b : ℤ} (hb : 3 ≤ b) : OddInverse b (X-1) := by
  refine ⟨b-2, X-C b+1,1,by omega,?_⟩
  simp only [map_sub,map_ofNat,oddQuad]
  ring

private theorem odd_inv_quad {a b : ℤ} (hne : a ≠ b) : OddInverse b (oddQuad a) := by
  refine ⟨b-a,C b-X,C a-X,sub_ne_zero.mpr hne.symm,?_⟩
  simp only [map_sub,oddQuad]
  ring

private theorem odd_inv_mul {b : ℤ} {P Q : ℤ[X]} (hp : OddInverse b P)
    (hq : OddInverse b Q) : OddInverse b (P*Q) := by
  obtain ⟨d,u,v,hd,hu⟩ := hp
  obtain ⟨e,w,z,he,hw⟩ := hq
  refine ⟨d*e,u*w,C d*z+v*(Q*w),mul_ne_zero hd he,?_⟩
  rw [show P*Q*(u*w) = P*u*(Q*w) by ring,hu,hw,map_mul]
  ring

/-- The integer lifts need only be distinct over the integers,
even at a prime where all the quadratic factors have the same reduction. -/
theorem odd_inverse {ι : Type*} (b c : ℤ) (a : ι → ℤ) (s : Finset ι)
    (hb : 3 ≤ b) (hc : c ≠ b) (ha : ∀ i ∈ s, a i ≠ b) :
    ∃ (d : ℕ) (U V : ℤ[X]), 0 < d ∧
      ((X-1)*oddQuad c*(∏ i ∈ s, oddQuad (a i)))*U = C (d:ℤ) + oddQuad b*V := by
  classical
  have h : OddInverse b (∏ i ∈ s, oddQuad (a i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,0,one_ne_zero,by simp⟩
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi]
      exact odd_inv_mul (odd_inv_quad (ha i (by simp)))
        (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))
  obtain ⟨d,u,v,hd,hu⟩ := odd_inv_mul (odd_inv_mul (odd_inv_diff hb) (odd_inv_quad hc)) h
  refine ⟨d.natAbs^2,u*C d,v*C d,pow_pos (Int.natAbs_pos.mpr hd) _,?_⟩
  rw [← mul_assoc,hu,Nat.cast_pow,Int.natCast_natAbs,sq_abs,map_pow]
  ring

end TongWorld.ArithmeticCuts
