import TongWorld.SliceGrid
import TongWorld.SliceTransfer

/-! # Integral commuting translations with fixed left and right vectors -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {p : ℕ} [Fact p.Prime]

private theorem lift_prime_inverse {x : ℤ} (hx : (x:ZMod p) ≠ 0) :
    ∃ t : ℤ, (t:ZMod p) * x = 1 := by
  refine ⟨((x:ZMod p)⁻¹).val,?_⟩
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,inv_mul_cancel₀ hx]

/-- A nonzero residue suffices to cancel the factor even modulo p². -/
theorem prime_pair_coprime {x : ℤ} (hx : (x:ZMod p) ≠ 0) : IsCoprime ((p:ℤ)^2) x := by
  obtain ⟨t,ht⟩ := lift_prime_inverse hx
  obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t*x-1) p).mp (by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_one,ht,sub_self])
  apply IsCoprime.pow_left
  refine ⟨-n,t,?_⟩
  linear_combination hn

variable {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]

/-- Clear the two common eigenvalue relations over the integers, then
scale their differences from zero by a lift of the same modular inverse.
Adding the identity fixes both vectors and restores the translations. -/
theorem normalized_slices (s : SliceGrid I d)
    (hh : ∀ i j k, (s.H i j k : ZMod p) = if i+j=k then 1 else 0)
    (hc : ∀ i j, s.transSlice i * s.transSlice j = s.transSlice j * s.transSlice i)
    (hw : ∀ i j, ((s.H i *ᵥ s.z) j:ZMod p) = s.z 0) (hz : (s.z 0:ZMod p) ≠ 0) :
    ∃ P : I → Matrix I I ℤ, (∀ i j, P i * P j = P j * P i) ∧
      (∀ i, s.y ᵥ* P i = s.y) ∧ (∀ i, P i *ᵥ (s.H 0 *ᵥ s.z) = s.H 0 *ᵥ s.z) ∧
      (∀ i j k, (P i j k:ZMod p) = if j+i=k then 1 else 0) := by
  let f := Int.castRingHom (ZMod p)
  have h₀ : f.mapMatrix (s.H 0) = 1 := by
    ext i j
    change (s.H 0 i j : ZMod p) = _
    rw [hh,zero_add,one_apply]
  have hdet : ((s.H 0).det : ZMod p) = 1 := by
    change f (s.H 0).det = _
    rw [f.map_det,h₀,det_one]
  have hM (i j k : I) : (s.transSlice i j k : ZMod p) = if i+j=k then 1 else 0 := by
    have hm : f.mapMatrix (s.transSlice i) = f.mapMatrix (s.H i) := by
      rw [SliceGrid.transSlice,map_mul,f.map_adjugate,h₀,adjugate_one,mul_one]
    exact (congrArg (fun M : Matrix I I (ZMod p) => M j k) hm).trans (hh i j k)
  obtain ⟨t,ht⟩ := lift_prime_inverse hz
  let w := s.H 0 *ᵥ s.z
  let L (i) := w 0 • s.transSlice i - ((s.H 0).det * (s.H i *ᵥ s.z) 0) • (1 : Matrix I I ℤ)
  have hcomm (i j) : Commute (L i) (L j) := by
    have h : Commute (s.transSlice i) (s.transSlice j) := hc i j
    have h' : Commute (L i) (s.transSlice j) :=
      (h.smul_left _).sub_left ((Commute.one_left _).smul_left _)
    exact (h'.smul_right _).sub_right ((Commute.one_right _).smul_right _)
  have hl (i) : s.y ᵥ* L i = 0 := by
    unfold L w
    rw [← mulVec_transpose,transpose_sub,transpose_smul,transpose_smul,transpose_one,
      sub_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,mulVec_transpose,one_mulVec,
      s.transfer_left,sub_self]
  have hr (i) : L i *ᵥ w = 0 := by
    unfold L w
    rw [sub_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,one_mulVec,s.transfer_right,sub_self]
  refine ⟨fun i => 1 + t • L i,?_,?_,?_,?_⟩
  · intro i j
    exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
      (((hcomm i j).smul_left t).smul_right t))
  · intro i
    rw [← mulVec_transpose,transpose_add,transpose_one,transpose_smul,add_mulVec,
      one_mulVec,smul_mulVec_assoc,mulVec_transpose,hl,smul_zero,add_zero]
  · intro i
    change (1 + t • L i) *ᵥ w = w
    rw [add_mulVec,one_mulVec,smul_mulVec_assoc,hr,smul_zero,add_zero]
  · intro i j k
    simp only [L,w,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply,
      Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,
      hw,hM,hdet,one_mul]
    rw [← mul_sub,← mul_assoc,ht,one_mul,add_sub_cancel,add_comm i j]

end TongWorld.ArithmeticCuts
