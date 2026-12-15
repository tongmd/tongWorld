import TongWorld.SliceTransfer

/-! # Commuting integral slices acting as weighted translations modulo m -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [Fintype I] [AddCommGroup I] {m d : ℕ}

/-- The translate identities make every coordinate divide every product
of two coordinates in the residue ring. These products generate one. -/
private theorem unit_direction (v : I → ℤ) (hv : ∃ u : I → ℤ, (∑ i, u i*v i) = 1)
    (h : ∀ i k j, (v (i+k):ZMod m)*v j = (v k:ZMod m)*v (i+j)) (k : I) :
    IsUnit (v k:ZMod m) := by
  obtain ⟨u,hu⟩ := hv
  have hs : (∑ i, (u i:ZMod m)*v i) = 1 := by
    simpa using congrArg (Int.cast : ℤ → ZMod m) hu
  apply isUnit_of_dvd_one
  rw [← one_mul (1:ZMod m),← hs,Finset.sum_mul]
  refine Finset.dvd_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [mul_mul_mul_comm]
  apply dvd_mul_of_dvd_right
  exact ⟨v (i-k+j),by simpa only [sub_add_cancel] using h (i-k) k j⟩

variable [DecidableEq I]

/-- Over the full residue ring the common kernel directions have unit
coordinates. The commuting integral lifts fix both vectors and translate
each input with a weight given by the ratio of two coordinates of w. -/
theorem unit_slices (s : SliceGrid I d) (hm : 2 ≤ m)
    (hh : ∀ i j k, (s.H i j k : ZMod m) = if i+j=k then 1 else 0)
    (hc : ∀ i j, s.transSlice i * s.transSlice j = s.transSlice j * s.transSlice i) :
    let w := s.H 0 *ᵥ s.z
    IsUnit ((s.y ᵥ* s.H 0) 0 : ZMod m) ∧ (∀ j, IsUnit (w j : ZMod m)) ∧
      ∃ P : I → Matrix I I ℤ, (∀ i j, P i * P j = P j * P i) ∧
        (∀ i, s.y ᵥ* P i = s.y) ∧ (∀ i, P i *ᵥ w = w) ∧
        ∀ i (v : I → ℤ) j, ((P i *ᵥ v) j : ZMod m) * (w (j+i) : ZMod m) =
          (w j : ZMod m) * (v (j+i) : ZMod m) := by
  intro w
  have hleft (i k : I) : ((s.y ᵥ* s.H i) k : ZMod m) = s.y (k-i) := by
    simp [vecMul,dotProduct,hh,← eq_sub_iff_add_eq']
  have hright (i k : I) : ((s.H i *ᵥ s.z) k : ZMod m) = s.z (i+k) := by
    simp [mulVec,dotProduct,hh,ite_mul]
  have hy := unit_direction (m := m) s.y s.py (by
    intro i k j
    have h := congrArg (Int.cast : ℤ → ZMod m) (s.left_cross (-i) k j)
    simpa only [Int.cast_mul,hleft,sub_neg_eq_add,sub_zero,add_comm k i,add_comm j i] using h)
  have hz := unit_direction (m := m) s.z s.pz (by
    intro i k j
    have h := congrArg (Int.cast : ℤ → ZMod m) (s.right_cross i k j)
    simpa only [Int.cast_mul,hright,zero_add] using h)
  refine ⟨by rw [hleft]; exact hy _,fun j => ?_,?_⟩
  · unfold w
    rw [hright]
    exact hz _
  let f := Int.castRingHom (ZMod m)
  have h₀ : f.mapMatrix (s.H 0) = 1 := by
    ext i j
    change (s.H 0 i j : ZMod m) = _
    rw [hh,zero_add,one_apply]
  have hdet : ((s.H 0).det : ZMod m) = 1 := by
    change f (s.H 0).det = _
    rw [f.map_det,h₀,det_one]
  have hM (i j k : I) : (s.transSlice i j k : ZMod m) = if j+i=k then 1 else 0 := by
    have h : f.mapMatrix (s.transSlice i) = f.mapMatrix (s.H i) := by
      rw [SliceGrid.transSlice,map_mul,f.map_adjugate,h₀,adjugate_one,mul_one]
    rw [add_comm j i]
    exact (congrArg (fun A : Matrix I I (ZMod m) => A j k) h).trans (hh i j k)
  let a (i : I) := (s.H 0).det * (s.H i *ᵥ s.z) 0
  let t (i : I) : ℤ := ((a i:ZMod m)⁻¹).val
  have ht (i : I) : (t i:ZMod m) * a i = 1 := by
    letI : NeZero m := ⟨by omega⟩
    unfold t
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    apply ZMod.inv_mul_of_unit
    unfold a
    rw [Int.cast_mul,hdet,one_mul,hright]
    exact hz _
  let L (i) := w 0 • s.transSlice i - a i • (1 : Matrix I I ℤ)
  have hcomm (i j) : Commute (L i) (L j) := by
    have h : Commute (s.transSlice i) (s.transSlice j) := hc i j
    have h' : Commute (L i) (s.transSlice j) :=
      (h.smul_left _).sub_left ((Commute.one_left _).smul_left _)
    exact (h'.smul_right _).sub_right ((Commute.one_right _).smul_right _)
  have hl (i) : s.y ᵥ* L i = 0 := by
    unfold L w a
    rw [← mulVec_transpose,transpose_sub,transpose_smul,transpose_smul,transpose_one,
      sub_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,mulVec_transpose,one_mulVec,
      s.transfer_left,sub_self]
  have hr (i) : L i *ᵥ w = 0 := by
    unfold L w a
    rw [sub_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,one_mulVec,s.transfer_right,sub_self]
  let P (i) := 1 + t i • L i
  have hfix (i) : P i *ᵥ w = w := by
    unfold P
    rw [add_mulVec,one_mulVec,smul_mulVec_assoc,hr,smul_zero,add_zero]
  refine ⟨P,?_,?_,hfix,?_⟩
  · intro i j
    exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
      (((hcomm i j).smul_left (t i)).smul_right (t j)))
  · intro i
    unfold P
    rw [← mulVec_transpose,transpose_add,transpose_one,transpose_smul,add_mulVec,
      one_mulVec,smul_mulVec_assoc,mulVec_transpose,hl,smul_zero,add_zero]
  · intro i v j
    have hact (x : I → ℤ) :
        ((P i *ᵥ x) j : ZMod m) = (t i:ZMod m)*w 0*x (j+i) := by
      have hshift : ((s.transSlice i *ᵥ x) j : ZMod m) = x (j+i) := by
        simp [mulVec,dotProduct,hM,ite_mul]
      simp only [P,L,add_mulVec,sub_mulVec,one_mulVec,smul_mulVec_assoc,Pi.add_apply,
        Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_sub,Int.cast_mul,
        hshift,mul_sub,← mul_assoc,ht,one_mul,add_sub_cancel]
    have hw := hact w
    rw [hfix] at hw
    rw [hact,hw,mul_right_comm]

end TongWorld.ArithmeticCuts
