import TongWorld.OrbitProducts
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # The integral span of a weighted translation orbit -/

namespace TongWorld.ArithmeticCuts
open Matrix

/-- The orbit of the origin vector spans a lattice containing every
vector after multiplication by one integer invertible modulo m. -/
theorem orbit_basis_span {J I A : Type*} [Fintype J] [Fintype I] [DecidableEq I]
    [AddCommGroup I] [CommRing A] {m : ℕ}
    (ρ : A →+* Matrix I I ℤ) (X : J → A) (n : J → ℕ) (g : J → I) (w : I → ℤ)
    (hw : ∀ j, IsUnit (w j : ZMod m))
    (hp : ∀ i (v : I → ℤ) j, ((ρ (X i) *ᵥ v) j : ZMod m) * (w (j+g i) : ZMod m) =
      (w j : ZMod m) * (v (j+g i) : ZMod m))
    (hb : Function.Bijective (fun r : ∀ i, Fin (n i) => ∑ i, (r i).val • g i)) :
    ∃ u : ℤ, IsUnit (u : ZMod m) ∧ ∀ v : I → ℤ, ∃ a : A,
      ρ a *ᵥ (Pi.single 0 1 : I → ℤ) = u • v := by
  choose r hr using fun i : I => hb.surjective (-i)
  change ∀ i : I, ∑ t, (r i t).val • g t = -i at hr
  let Y := fun i : I => orbitWord X (fun j => (r i j).val)
  let B : Matrix I I ℤ := Matrix.of (fun j i => ρ (Y i) j 0)
  have hentry (j i : I) :
      (B j i : ZMod m) * (w (j-i) : ZMod m) =
        (w j : ZMod m) * ((Pi.single 0 (1:ℤ) : I → ℤ) (j-i) : ZMod m) := by
    have h := orbit_word_action ρ X g w hw hp (fun t => (r i t).val) (Pi.single 0 1) j
    rw [mulVec_single_one,transpose_apply,hr i,← sub_eq_add_neg] at h
    exact h
  let f := Int.castRingHom (ZMod m)
  have hdiag : f.mapMatrix B = diagonal fun i => (B i i : ZMod m) := by
    ext j i
    change (B j i : ZMod m) = _
    by_cases he : j = i
    · subst j
      rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ he]
      apply (hw (j-i)).mul_right_cancel
      rw [hentry,zero_mul]
      simp [Pi.single_apply,sub_ne_zero.mpr he]
  refine ⟨B.det,?_,fun v => ?_⟩
  · change IsUnit (f B.det)
    rw [f.map_det,hdiag,det_diagonal,IsUnit.prod_univ_iff]
    intro i
    apply isUnit_of_mul_isUnit_left (y := (w (i-i) : ZMod m))
    rw [hentry,sub_self,Pi.single_eq_same,Int.cast_one,mul_one]
    exact hw i
  · let t := B.adjugate *ᵥ v
    refine ⟨∑ i, t i • Y i,?_⟩
    calc
      ρ (∑ i, t i • Y i) *ᵥ (Pi.single 0 1 : I → ℤ) = B *ᵥ t := by
        rw [mulVec_single_one,map_sum]
        ext j
        simp only [transpose_apply,Matrix.sum_apply,map_zsmul,Matrix.smul_apply,smul_eq_mul,
          mulVec,dotProduct,B,of_apply,mul_comm]
      _ = B.det • v := by
        unfold t
        rw [mulVec_mulVec,mul_adjugate,smul_mulVec_assoc,one_mulVec]

end TongWorld.ArithmeticCuts
