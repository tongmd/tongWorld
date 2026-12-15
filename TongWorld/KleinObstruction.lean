import TongWorld.SliceGrid
import TongWorld.KleinShift

/-! # A factor of four from commuting slices of the Klein table -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {d : ℕ} (s : SliceGrid KleinLabel d)
  (hh : ∀ i j k, (s.H i j k : ZMod 2) = if i+j=k then 1 else 0)

include hh

/-- Both primitive directions and all slice images of the right one are odd. -/
theorem klein_vectors :
    (∀ i, (s.y i : ZMod 2) = 1) ∧ (∀ i, (s.z i : ZMod 2) = 1) ∧
    ∀ i j, ((s.H i *ᵥ s.z) j : ZMod 2) = 1 := by
  have hz := klein_shift_parity s.H s.z s.pz hh s.right_cross
  refine ⟨klein_shift_parity (fun i => (s.H i)ᵀ) s.y s.py (klein_shift_transpose s.H hh)
    (fun i j k => by simpa only [mulVec_transpose] using s.left_cross i j k),hz,?_⟩
  intro i j
  simp [mulVec,dotProduct,hh,hz]

private theorem klein_transfer :
    ((s.H 0).det : ZMod 2) = 1 ∧
      ∀ i j k, (s.transSlice i j k : ZMod 2) = if i+j=k then 1 else 0 := by
  let f := Int.castRingHom (ZMod 2)
  have h₀ : f.mapMatrix (s.H 0) = 1 := by
    ext i j
    change (s.H 0 i j : ZMod 2) = _
    rw [hh,zero_add,one_apply]
  constructor
  · change f (s.H 0).det = _
    rw [f.map_det,h₀,det_one]
  · have hm (i) : f.mapMatrix (s.transSlice i) = f.mapMatrix (s.H i) := by
      rw [SliceGrid.transSlice,map_mul,f.map_adjugate,h₀,adjugate_one,mul_one]
    intro i j k
    exact (congrArg (fun M : Matrix KleinLabel KleinLabel (ZMod 2) => M j k) (hm i)).trans
      (hh i j k)

omit hh in
private theorem klein_unit {x : ℤ} (hx : (x : ZMod 2) = 1) : IsCoprime (4:ℤ) x := by
  obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-1) 2).mp (by simp [hx])
  norm_num at hn
  refine ⟨n^2,1-2*n,?_⟩
  rw [show x = 2*n+1 by omega]
  ring

/-- Subtract the two common eigenvalues after clearing denominators.
The resulting two commuting matrices give a pairing divisible by four. -/
theorem klein_obstruction
    (hc : ∀ i j, s.transSlice i * s.transSlice j = s.transSlice j * s.transSlice i)
    (hL : ∀ i, (s.H 0 *ᵥ s.z) 0 • (s.y ᵥ* s.transSlice i) =
      ((s.H 0).det * (s.H i *ᵥ s.z) 0) • s.y)
    (hR : ∀ i, (s.H 0 *ᵥ s.z) 0 • (s.transSlice i *ᵥ (s.H 0 *ᵥ s.z)) =
      ((s.H 0).det * (s.H i *ᵥ s.z) 0) • (s.H 0 *ᵥ s.z)) : 4 ∣ d := by
  obtain ⟨hy,_,hw⟩ := klein_vectors s hh
  obtain ⟨hdet,hM⟩ := klein_transfer s hh
  let w := s.H 0 *ᵥ s.z
  let L (i) := w 0 • s.transSlice i - ((s.H 0).det * (s.H i *ᵥ s.z) 0) • (1 : Matrix _ _ ℤ)
  have hcomm (i j) : Commute (L i) (L j) := by
    have h : Commute (s.transSlice i) (s.transSlice j) := hc i j
    have h' : Commute (L i) (s.transSlice j) :=
      (h.smul_left _).sub_left ((Commute.one_left _).smul_left _)
    exact (h'.smul_right _).sub_right ((Commute.one_right _).smul_right _)
  have hl (i) : s.y ᵥ* L i = 0 := by
    unfold L w
    rw [← mulVec_transpose,transpose_sub,transpose_smul,transpose_smul,transpose_one,
      sub_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,mulVec_transpose,one_mulVec,hL,sub_self]
  have hr (i) : L i *ᵥ w = 0 := by
    unfold L w
    rw [sub_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,one_mulVec,hR,sub_self]
  have hmod (i j k) : (L i j k : ZMod 2) =
      (if j=k then 1 else 0) + (if j+i=k then 1 else 0) := by
    have hs : ∀ x y : ZMod 2, x-y=y+x := by decide
    simp only [L,w,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply,
      Int.cast_sub,Int.cast_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,hw,hM,hdet,one_mul]
    rw [hs,add_comm i j]
  have hp := klein_pairing (L (1,0)) (L (0,1)) s.y w (hcomm _ _) (hl _) (hr _)
    hy (hw 0) (hmod _) (hmod _)
  have hy' : ((s.y ᵥ* s.H 0) 0 : ZMod 2) = 1 := by
    simp [vecMul,dotProduct,hy,hh]
  apply Int.natCast_dvd_natCast.mp
  apply (klein_unit (hw 0 0)).dvd_of_dvd_mul_right
  apply (klein_unit hy').dvd_of_dvd_mul_right
  rw [s.pairing_identity]
  exact dvd_mul_of_dvd_right hp _

end TongWorld.ArithmeticCuts
