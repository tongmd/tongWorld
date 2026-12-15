import TongWorld.DeformedResidue
import Mathlib.Data.ZMod.Basic

/-! # Two congruences for a translated deformed column -/

namespace TongWorld.ArithmeticCuts
open Matrix

/-- The translated column reduces to the addition table modulo m and to
a product of three vectors modulo D. -/
theorem deformed_congruence {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m : ℕ} (A : Matrix I I ℤ) (R : I → Matrix I I ℤ) (z : I)
    (hR : ∀ i, A*R i = R i*A)
    (hmod : ∀ i j k, (R i j k:ZMod m) = if j+i=k then 1 else 0)
    (c : ℤ) (horbit : ∀ g : I, ∃ v : Fin (Fintype.card I) → ℤ, ∀ j : I,
      (∑ k : Fin (Fintype.card I), v k * (A^k.val) 0 j) = if j = g then c else 0)
    (t D : ℤ) (hmt : (m:ℤ) ∣ t) (hc : IsCoprime c D) (ht : IsCoprime t D) (r : I → ℤ)
    (hr : r + t • (A *ᵥ r) = D • (Pi.single z 1 : I → ℤ)) :
    let V := fun i j k => (R j *ᵥ (R (z-k) *ᵥ r)) i
    (∀ i j k, (m:ℤ) ∣ (if i+j=k then D else 0) - V i j k) ∧
      ∃ q s : I → ℤ, ∀ i j k, D ∣ V i j k - r i*q j*s k := by
  have hr' (i : I) : r i + t*(A *ᵥ r) i = D * (Pi.single z (1:ℤ) : I → ℤ) i :=
    congrFun hr i
  constructor
  · have hs (j : I) (v : I → ℤ) (i : I) : ((R j *ᵥ v) i : ZMod m) = v (i+j) := by
      simp [mulVec,dotProduct,hmod,ite_mul]
    have ht₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd t m).mpr hmt
    have hm (i : I) : (r i : ZMod m) = if i=z then D else 0 := by
      have h := congrArg (Int.cast : ℤ → ZMod m) (hr' i)
      simpa [Pi.single_apply,ht₀,mul_ite] using h
    intro i j k
    have he : i+j+(z-k) = z ↔ i+j=k := by
      rw [sub_eq_add_neg,add_comm z,← add_assoc,add_eq_right,← sub_eq_add_neg,sub_eq_zero]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hs,hs,hm]
    simp [he]
  · have hd (i : I) : D ∣ r i + t*(A *ᵥ r) i := ⟨_,hr' i⟩
    choose q hq using fun j => deformed_residue A (R j) (hR j) c horbit t D hc ht r hd
    refine ⟨q,fun k => q (z-k),fun i j k => ?_⟩
    have h₁ := deformed_image (R j) (hq (z-k)) i
    have h₂ := dvd_mul_of_dvd_right (hq j i) (q (z-k))
    convert dvd_add h₁ h₂ using 1
    ring

end TongWorld.ArithmeticCuts
