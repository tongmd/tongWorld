import TongWorld.PencilSlice
import TongWorld.PencilSelect

/-! # An invertible minor independent of the second contraction -/

namespace TongWorld.ArithmeticCuts.Pencil

open TriCut Matrix

variable {n t : ℕ} {K : Type*} [Field K]

/-- The first n-t indices in each of the first two slots. -/
def twoIndex (ht : t ≤ n) : Fin (n-t) ⊕ Fin (n-t) → Slot n
  | .inl i => (0, Fin.castLE (Nat.le.intro (Nat.sub_add_cancel ht)) i)
  | .inr i => (1, Fin.castLE (Nat.le.intro (Nat.sub_add_cancel ht)) i)

/-- Reversing the columns of the leading square in the first slice
makes it upper triangular with nonzero diagonal. -/
private theorem slice_corner {A B : Table n K} {f : V n K}
    (hs : Splits A B) (hx : f ∈ null A) (hf : AtOrder f t) :
    let e := Fin.castLE (Nat.sub_le n t)
    ((slice B f).submatrix e (fun j : Fin (n-t) => e j.rev)).det ≠ 0 := by
  let e := Fin.castLE (Nat.sub_le n t)
  let P := (slice B f).submatrix e (fun j : Fin (n-t) => e j.rev)
  have hord (j : Fin (n-t)) :
      AtOrder (prod f (Pi.single (e j.rev) 1)) (e j).rev.val := by
    have he : AtOrder (Pi.single (e j.rev) 1 : V n K) (e j.rev).val :=
      ⟨fun i hi => Pi.single_eq_of_ne (by omega : i ≠ e j.rev) _,
        e j.rev,rfl,by simp⟩
    have hsum : t+(e j.rev).val = (e j).rev.val := by
      rw [Fin.val_rev,show (e j.rev).val = j.rev.val by rfl,Fin.val_rev,
        show (e j).val = j.val by rfl]
      omega
    rw [← hsum]
    exact prod_order hf he (by omega)
  have he (i j : Fin (n-t)) :
      P i j = prod f (Pi.single (e j.rev) 1) (e i).rev := by
    have hm := mul_right hs hx (Pi.single (e j.rev) 1)
    rw [mulVec_single_one] at hm
    exact congrFun hm (e i)
  have htri : P.BlockTriangular id := by
    intro i j h
    rw [he]
    apply (hord j).1
    change j < i at h
    rw [Fin.val_rev,Fin.val_rev,show (e i).val = i.val by rfl,show (e j).val = j.val by rfl]
    omega
  change P.det ≠ 0
  rw [det_of_upperTriangular htri]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [he]
  obtain ⟨k,hk,hn⟩ := (hord i).2
  rwa [← Fin.ext hk]

/-- The pivot uses only the first slice and is nonsingular for every
choice of the other two slices. -/
theorem two_minor {A B : Table n K} {f : V n K} (ht : t ≤ n)
    (hs : Splits A B) (hx : f ∈ null A) (hf : AtOrder f t)
    (Q Q' W : Matrix (Fin n) (Fin n) K) :
    (block (slice B f) Q W).submatrix (twoIndex ht) (twoIndex ht) =
      (block (slice B f) Q' W).submatrix (twoIndex ht) (twoIndex ht) ∧
    ((block (slice B f) Q W).submatrix (twoIndex ht) (twoIndex ht)).det ≠ 0 := by
  constructor
  · ext i j
    rcases i with i|i <;> rcases j with j|j <;> rfl
  let M := (block (slice B f) Q W).submatrix (twoIndex ht) (twoIndex ht)
  let e := Fin.castLE (Nat.sub_le n t)
  let P := (slice B f).submatrix e (fun j : Fin (n-t) => e j.rev)
  let σ : Equiv.Perm (Fin (n-t) ⊕ Fin (n-t)) :=
    (Equiv.sumCongr Fin.revPerm Fin.revPerm).trans (Equiv.sumComm _ _)
  have hP : P.det ≠ 0 := slice_corner hs hx hf
  have he : M.submatrix id σ = fromBlocks P 0 0 (-P) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> rfl
  have hu : (M.submatrix id σ).det ≠ 0 := by
    rw [he,det_fromBlocks_zero₁₂,det_neg]
    exact mul_ne_zero hP (mul_ne_zero (by simp) hP)
  intro h
  apply hu
  rw [det_permute',show M.det = 0 from h,mul_zero]

end TongWorld.ArithmeticCuts.Pencil
