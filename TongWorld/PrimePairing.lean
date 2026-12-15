import TongWorld.PrimePlane
import Mathlib.Algebra.GeomSum

/-! # An integral pairing for commuting lifts of translations on a prime plane -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {p : ℕ} [Fact p.Prime]

private theorem fixed_orbit {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (y : I → ℤ) (hy : y ᵥ* M = y) (n : ℕ) :
    y ᵥ* orbitSum n M = (n:ℤ) • y := by
  have hp (k : ℕ) : y ᵥ* M^k = y := by
    induction k with
    | zero => rw [pow_zero, vecMul_one]
    | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, hy]
  unfold orbitSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, vecMul_add, ih, hp, Nat.cast_succ, add_smul, one_smul]

private theorem plane_multiple (x : PrimePlane p → ℤ) (hx : ∀ i, (x i:ZMod p) = 0) :
    ∃ z : PrimePlane p → ℤ, x = (p:ℤ) • z := by
  have hd (i) : (p:ℤ) ∣ x i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hx i)
  choose z hz using hd
  exact ⟨z,funext hz⟩

/-- The first coordinate tests a horizontal difference by summation by parts.
It is unchanged by vertical translations, so a full vertical orbit contributes
p copies of the same weighted sum in characteristic p. -/
private theorem plane_weighted_sum (r v : PrimePlane p → ZMod p) (c : ZMod p)
    (h : ∀ i, r i - r (i+(1,0)) = c * ∑ j : ZMod p, v (i+(0,j))) :
    ∑ i, r i = 0 := by
  have ht : (∑ i : PrimePlane p, (i.1-1)*r i) =
      ∑ i : PrimePlane p, i.1*r (i+(1,0)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1,0)) (fun i : PrimePlane p => (i.1-1)*r i)]
    simp
  have hv (j : ZMod p) : (∑ i : PrimePlane p, i.1*c*v (i+(0,j))) =
      ∑ i : PrimePlane p, i.1*c*v i := by
    rw [← Equiv.sum_comp (Equiv.addRight (0,j)) (fun i : PrimePlane p => i.1*c*v i)]
    simp
  calc
    _ = ∑ i : PrimePlane p, i.1 * (r i - r (i+(1,0))) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← ht,sub_mul,one_mul,sub_sub_cancel]
    _ = ∑ j : ZMod p, ∑ i : PrimePlane p, i.1*c*v (i+(0,j)) := by
      simp only [h,← mul_assoc,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = 0 := by
      simp only [hv,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
        ZMod.natCast_self,zero_mul]

/-- The common left fixed vector and a right fixed vector of the first
translation pair to a multiple of p² over the integers. -/
theorem plane_pairing (P Q : Matrix (PrimePlane p) (PrimePlane p) ℤ)
    (y w : PrimePlane p → ℤ) (hc : P*Q = Q*P)
    (hL : y ᵥ* P = y) (hL' : y ᵥ* Q = y) (hR : P *ᵥ w = w)
    (hy : ∀ i, (y i : ZMod p) = y 0) (hw : ∀ i, (w i : ZMod p) = w 0)
    (hP : ∀ i j, (P i j:ZMod p) = if i+(1,0)=j then 1 else 0)
    (hQ : ∀ i j, (Q i j:ZMod p) = if i+(0,1)=j then 1 else 0) :
    (p:ℤ)^2 ∣ y ⬝ᵥ w := by
  let e : PrimePlane p → ℤ := Pi.single 0 1
  let S := orbitSum p Q
  let s := orbitSum p P *ᵥ (S *ᵥ e)
  have hs (i) : (s i:ZMod p) = 1 := plane_delta P Q hP hQ i
  obtain ⟨r,hr⟩ := plane_multiple (w - w 0 • s) (by
    intro i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,hs,mul_one]
    exact sub_eq_zero.mpr (hw i))
  have hwr : w = w 0 • s + (p:ℤ) • r := by rw [← hr,add_sub_cancel]
  obtain ⟨v,hv⟩ := plane_multiple ((1-P^p) *ᵥ e) (by
    intro i
    rw [sub_mulVec,one_mulVec,Pi.sub_apply,Int.cast_sub,plane_period P (1,0) hP,sub_self])
  have hcomm : (1-P^p)*S = S*(1-P^p) := by
    rw [sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one]
    congr 1
    unfold S orbitSum
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => ((show Commute P Q from hc).pow_left p).pow_right i
  have hstep : (1-P) *ᵥ s = (p:ℤ) • (S *ᵥ v) := by
    have hgeom : (1-P) * orbitSum p P = 1-P^p := mul_neg_geom_sum P p
    unfold s
    rw [mulVec_mulVec,hgeom,mulVec_mulVec,hcomm,← mulVec_mulVec,hv,mulVec_smul]
  have hz : (p:ℤ) • (w 0 • (S *ᵥ v) + (1-P) *ᵥ r) = 0 := by
    rw [smul_add,smul_comm (p:ℤ) (w 0),← hstep,
      ← mulVec_smul (1-P) (w 0) s,← mulVec_smul (1-P) (p:ℤ) r,
      ← mulVec_add,← hwr,sub_mulVec,one_mulVec,hR,sub_self]
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he := (smul_eq_zero.mp hz).resolve_left hp
  have hr0 : (∑ i, (r i:ZMod p)) = 0 := by
    apply plane_weighted_sum (fun i => (r i:ZMod p)) (fun i => (v i:ZMod p)) (-(w 0:ZMod p))
    intro i
    have h := congrArg (Int.cast : ℤ → ZMod p) (congrFun he i)
    rw [sub_mulVec,one_mulVec] at h
    simp only [S,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply,
      Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_zero,plane_shift P (1,0) hP,
      plane_orbit Q (0,1) hQ,mul_zero,mul_one] at h
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
  have hd : (p:ℤ) ∣ y ⬝ᵥ r := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [dotProduct,Int.cast_sum,Int.cast_mul,hy,← Finset.mul_sum,hr0,mul_zero]
  have hys : (p:ℤ)^2 ∣ y ⬝ᵥ s := by
    unfold s S
    rw [dotProduct_mulVec,fixed_orbit P y hL,smul_dotProduct,dotProduct_mulVec,
      fixed_orbit Q y hL',smul_dotProduct,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    exact dvd_mul_right _ _
  rw [hwr,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_right hys _) (by rw [sq]; exact mul_dvd_mul (dvd_refl _) hd)

end TongWorld.ArithmeticCuts
