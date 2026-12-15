import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # A divisibility obstruction for commuting lifts of Klein translations -/

namespace TongWorld.ArithmeticCuts
open Matrix

abbrev KleinLabel := ZMod 2 × ZMod 2

private theorem klein_action (M : Matrix KleinLabel KleinLabel ℤ) (p : KleinLabel)
    (hM : ∀ i j, (M i j : ZMod 2) =
      (if i = j then 1 else 0) + (if i+p = j then 1 else 0))
    (x : KleinLabel → ℤ) (i : KleinLabel) :
    ((M *ᵥ x) i : ZMod 2) = (x i : ZMod 2) + x (i+p) := by
  simp [mulVec, dotProduct, hM, add_mul, ite_mul, Finset.sum_add_distrib]

private theorem klein_half (x : KleinLabel → ℤ) (h : ∀ i, (x i : ZMod 2) = 0) :
    ∃ z : KleinLabel → ℤ, x = (2:ℤ) • z := by
  have hd (i) : (2:ℤ) ∣ x i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h i)
  choose z hz using hd
  exact ⟨z,funext hz⟩

/-- The two horizontal sums of r agree modulo two. -/
private theorem klein_pair_sum (r v y : KleinLabel → ℤ)
    (hy : ∀ i, (y i : ZMod 2) = 1)
    (h : ∀ i : KleinLabel, ((r i : ZMod 2) + r (i+(1,0))) +
      ((v i : ZMod 2) + v (i+(0,1))) = 0) :
    (2:ℤ) ∣ y ⬝ᵥ r := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, hy, one_mul]
  have hu : (Finset.univ : Finset KleinLabel) = {(0,0),(1,0),(0,1),(1,1)} := by decide
  rw [hu,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  have h₀ : ((r (0,0) : ZMod 2) + r (1,0)) + ((v (0,0) : ZMod 2) + v (0,1)) = 0 :=
    h (0,0)
  have h₁ : ((r (0,1) : ZMod 2) + r (1,1)) + ((v (0,1) : ZMod 2) + v (0,0)) = 0 :=
    h (0,1)
  have he := add_right_cancel (h₀.trans ((add_comm (v (0,1) : ZMod 2) (v (0,0))).symm ▸ h₁).symm)
  rw [← add_assoc,he,← two_mul,show (2:ZMod 2) = 0 by decide,zero_mul]

/-- A common odd left and right null-vector pair of the first lift
has pairing divisible by four in the presence of a commuting second lift. -/
theorem klein_pairing (A B : Matrix KleinLabel KleinLabel ℤ) (y w : KleinLabel → ℤ)
    (hc : A*B = B*A) (hleft : y ᵥ* A = 0) (hright : A *ᵥ w = 0)
    (hy : ∀ i, (y i : ZMod 2) = 1) (hw : ∀ i, (w i : ZMod 2) = 1)
    (hA : ∀ i j, (A i j : ZMod 2) =
      (if i = j then 1 else 0) + (if i+(1,0) = j then 1 else 0))
    (hB : ∀ i j, (B i j : ZMod 2) =
      (if i = j then 1 else 0) + (if i+(0,1) = j then 1 else 0)) :
    (4:ℤ) ∣ y ⬝ᵥ w := by
  let s := A *ᵥ (fun i => B i 0)
  have hs : ∀ i, (s i : ZMod 2) = 1 := by
    intro i
    unfold s
    rw [klein_action _ _ hA,hB,hB]
    revert i
    decide
  obtain ⟨r,hr⟩ := klein_half (w-s) (by intro i; simp [hw,hs])
  have hw' : w = s + (2:ℤ) • r := by rw [← hr,add_sub_cancel]
  obtain ⟨v,hv⟩ := klein_half (A *ᵥ (fun i => A i 0)) (by
    intro i
    rw [klein_action _ _ hA,hA,hA]
    revert i
    decide)
  have hs' : s = B *ᵥ (fun i => A i 0) :=
    funext fun i => congrArg (fun M : Matrix KleinLabel KleinLabel ℤ => M i 0) hc
  have hAs : A *ᵥ s = (2:ℤ) • (B *ᵥ v) := by
    rw [hs',mulVec_mulVec,hc,← mulVec_mulVec,hv,mulVec_smul]
  rw [hw',mulVec_add,hAs,mulVec_smul] at hright
  have hsum (i) : (A *ᵥ r) i + (B *ᵥ v) i = 0 := by
    have h := congrFun hright i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    omega
  have hp : (2:ℤ) ∣ y ⬝ᵥ r := by
    apply klein_pair_sum r v y hy
    intro i
    rw [← klein_action _ _ hA, ← klein_action _ _ hB, ← Int.cast_add, hsum, Int.cast_zero]
  have hz : y ⬝ᵥ s = 0 := by
    unfold s
    rw [dotProduct_mulVec,hleft,zero_dotProduct]
  rw [hw',dotProduct_add,hz,zero_add,dotProduct_smul,smul_eq_mul]
  exact mul_dvd_mul (dvd_refl (2:ℤ)) hp

end TongWorld.ArithmeticCuts
