import TongWorld.SliceCommute
import TongWorld.FeasibleSlices

/-! # A commutation law for lifts of finite abelian addition -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    {d m : ℕ} {ε : ℝ}

/-- At zero the integral lift reduces to the identity. Both primitive
directions are nonzero at the origin even for composite modulus. -/
theorem slice_coordinates (s : SliceGrid I d) (hm : 2 ≤ m)
    (hh : ∀ i j k, (s.H i j k : ZMod m) = if i+j=k then 1 else 0) :
    (s.H 0).det ≠ 0 ∧ s.y 0 ≠ 0 ∧ s.z 0 ≠ 0 ∧ (s.H 0 *ᵥ s.z) 0 ≠ 0 := by
  haveI : Fact (1 < m) := ⟨hm⟩
  have hl (i k : I) : ((s.y ᵥ* s.H i) k : ZMod m) = s.y (k-i) := by
    simp [vecMul,dotProduct,hh,← eq_sub_iff_add_eq']
  have hr (i k : I) : ((s.H i *ᵥ s.z) k : ZMod m) = s.z (i+k) := by
    simp [mulVec,dotProduct,hh,ite_mul]
  have hz : (s.z 0 : ZMod m) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ZMod m)
    apply primitive_pair_cancel s.z s.z s.pz s.pz
    intro i j
    have e := congrArg (Int.cast : ℤ → ZMod m) (s.right_cross i 0 j)
    simpa only [Int.cast_mul,hr,add_zero,zero_add,h,zero_mul,one_mul] using e
  refine ⟨?_,?_,fun h => hz (by simp [h]),?_⟩
  · let f := Int.castRingHom (ZMod m)
    have h₀ : f.mapMatrix (s.H 0) = 1 := by
      ext i j
      change (s.H 0 i j : ZMod m) = _
      rw [hh,zero_add,one_apply]
    intro h
    have hp : f (s.H 0).det = 1 := by rw [f.map_det,h₀,det_one]
    rw [h,map_zero] at hp
    exact zero_ne_one hp
  · intro h
    apply one_ne_zero (α := ZMod m)
    apply primitive_pair_cancel s.y s.y s.py s.py
    intro i j
    have e := congrArg (Int.cast : ℤ → ZMod m) (s.left_cross (-i) 0 j)
    simpa only [Int.cast_mul,hl,zero_sub,neg_neg,sub_zero,h,Int.cast_zero,zero_mul,one_mul] using e
  · intro h
    apply hz
    simpa [h] using (hr 0 0).symm

/-- Small residuals force the integral lifted slices to commute after
normalization by the adjugate of the zero slice. -/
theorem addition_slice_commute (hm : 2 ≤ m) (he : 0 < ε)
    (hf : MergeFeasible (fun i j : I => i+j) m d ε)
    (hs : 2*(d:ℝ)*((Fintype.card I:ℝ)^2*ε)^Fintype.card I < 1) :
    ∃ s : SliceGrid I d, (∀ i j k, (s.H i j k : ZMod m) = if i+j=k then 1 else 0) ∧
      (∀ i j k, |(s.F i j k:ℝ)| ≤ (d:ℝ)*(ε*Fintype.card I)) ∧
      ∀ i j, s.transSlice i * s.transSlice j = s.transSlice j * s.transSlice i := by
  have hn : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hroot : Real.sqrt (Fintype.card I) ≤ (Fintype.card I:ℝ)^2 := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hn (by decide : 2 ≠ 0)⟩).trans ?_
    exact le_self_pow₀ hn (by decide)
  have hsmall : (d:ℝ)*(Real.sqrt (Fintype.card I)*ε)^Fintype.card I < 1 := by
    refine lt_of_le_of_lt (mul_le_mul ?_ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hroot he.le) _) (by positivity) (by positivity)) hs
    linarith only [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨s,hh,hb⟩ := feasible_slices he hf hsmall
  obtain ⟨hdet,hy,hz,hw⟩ := slice_coordinates s hm hh
  refine ⟨s,hh,hb,s.commute (by positivity : 0 < ε*(Fintype.card I:ℝ)) hb ?_ hdet hy hz hw⟩
  rwa [mul_comm ε,← mul_assoc (Fintype.card I:ℝ),← sq]

end TongWorld.ArithmeticCuts
