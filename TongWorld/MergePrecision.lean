import TongWorld.AbelianRecords
import TongWorld.GroupPencil
import TongWorld.IntegralOuter
import TongWorld.ToleranceLower

/-! # Precision for arbitrary exact endpoint records -/

namespace TongWorld.ArithmeticCuts
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {m d p : ℕ} {ε : ℝ}

/-- One rational product, with a common denominator on its entries. -/
def MergeFeasible (D : I → I → I) (m d : ℕ) (ε : ℝ) : Prop :=
  0 < d ∧ ∃ (a b c : I → ℝ) (A G : I → I → I → ℤ) (E : I → I → I → ℝ),
    (∀ i j k, a i * b j * c k = (A i j k:ℝ)/d) ∧
    (∀ i j k, a i * b j * c k + (m:ℝ)*G i j k + E i j k =
      if D i j = k then 1 else 0) ∧
    (∑ i, ∑ j, ∑ k, E i j k ^ 2) ≤ ε^2 * (Fintype.card I:ℝ)^2

def mergeMinimum (D : I → I → I) (m : ℕ) (ε : ℝ) (r : Bool) : ℕ :=
  sInf {d | MergeFeasible D m d ε ∧ (r = true → Nat.Coprime d m)}

theorem merge_minimum_le {D : I → I → I} {r : Bool} (h : MergeFeasible D m d ε)
    (hr : r = true → Nat.Coprime d m) : mergeMinimum D m ε r ≤ d :=
  Nat.sInf_le (s := {d | MergeFeasible D m d ε ∧ (r = true → Nat.Coprime d m)}) ⟨h,hr⟩

omit [DecidableEq I] in
private theorem entry_bound (E : I → I → I → ℝ) (he : 0 ≤ ε)
    (hE : ∑ i, ∑ j, ∑ k, E i j k ^ 2 ≤ ε^2 * (Fintype.card I:ℝ)^2)
    (i j k : I) : |E i j k| ≤ ε * Fintype.card I := by
  have hl : E i j k ^ 2 ≤ ε^2 * (Fintype.card I:ℝ)^2 := by
    refine le_trans ?_ hE
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ y, ∑ z, E x y z^2)
      (fun _ _ => by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => ∑ z, E i y z^2)
      (fun _ _ => by positivity) (Finset.mem_univ j))
    exact Finset.single_le_sum (fun z _ => sq_nonneg (E i j z)) (Finset.mem_univ k)
  rw [← mul_pow,← sq_abs] at hl
  exact le_of_sq_le_sq hl (by positivity)

/-- A common prime of the group order and modulus costs one more power
of the reciprocal tolerance if the denominator avoids that prime. -/
theorem addition_pencil_lower [AddCommGroup I] (hp : Nat.Prime p) (hpN : p ∣ Fintype.card I)
    (hpm : p ∣ m) (hpd : ¬p ∣ d) (he : 0 ≤ ε)
    (hf : MergeFeasible (fun x y : I => x+y) m d ε) :
    1 ≤ (d:ℝ)*((Fintype.card I:ℝ)*((1+(p:ℝ))*ε*Fintype.card I))^Fintype.card I := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,a,b,c,A,G,E,ha,h,hE⟩ := hf
  obtain ⟨u,v,w,hw⟩ := integral_outer A (fun i => (d:ℝ)*a i) b c (by
    intro i j k
    rw [mul_assoc, mul_assoc,← mul_assoc (a i),ha,mul_div_cancel₀ _ (by positivity)])
  let T (x y z : I) : ℤ := (if x+y = -z then 1 else 0) - m*G x y (-z)
  apply group_pencil_bound hpN hd hpd he T u v (fun z => w (-z))
  · intro x y z
    have hm := (ZMod.natCast_zmod_eq_zero_iff_dvd m p).mpr hpm
    simp only [T,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_mul,
      Int.cast_natCast,hm,zero_mul,sub_zero,eq_neg_iff_add_eq_zero]
  · intro x y z
    have hprod : (u x:ℝ)*v y*w (-z) = (d:ℝ)*(a x*b y*c (-z)) := by
      rw [ha,mul_div_cancel₀ _ (by positivity),hw]
      push_cast
      rfl
    have ht : (T x y z:ℝ) = a x*b y*c (-z) + E x y (-z) := by
      simp only [T,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_mul,Int.cast_natCast]
      linarith only [h x y (-z)]
    rw [ht,hprod,mul_add,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg d),mul_assoc]
    exact mul_le_mul_of_nonneg_left (entry_bound E he hE x y (-z)) (by positivity)

variable {H : Type*} [Group H] [MulAction H I] (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)

include ht hD in
theorem record_pencil_lower (hp : Nat.Prime p) (hpN : p ∣ Fintype.card I)
    (hpm : p ∣ m) (hpd : ¬p ∣ d) (he : 0 ≤ ε) (hf : MergeFeasible D m d ε) :
    1 ≤ (d:ℝ)*((Fintype.card I:ℝ)*((1+(p:ℝ))*ε*Fintype.card I))^Fintype.card I := by
  letI := RecordMerge.recordGroup o D ht hD
  exact addition_pencil_lower hp hpN hpm hpd he hf

end
end TongWorld.ArithmeticCuts
