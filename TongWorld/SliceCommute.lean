import TongWorld.SliceTransfer
import TongWorld.KernelCompression
import TongWorld.BorderSmall
import TongWorld.BorderDivisibility

/-! # Exact commutation from the integer grid and a small residual -/

namespace TongWorld.ArithmeticCuts.SliceGrid
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] [Zero I] {d : ℕ} (s : SliceGrid I d)

/-- On the complement of the zero coordinate, a Cramer entry has degree
N in the error but the antisymmetric difference is divisible by d^(N-1). -/
theorem compressed_commute {η : ℝ} (he : 0 < η)
    (hf : ∀ i j k, |(s.F i j k:ℝ)| ≤ (d:ℝ)*η)
    (hs : 2*(d:ℝ)*((Fintype.card I:ℝ)*η)^Fintype.card I < 1) (i j : I) :
    dropIndex 0 (s.F i) * (dropIndex 0 (s.F 0)).adjugate * dropIndex 0 (s.F j) =
    dropIndex 0 (s.F j) * (dropIndex 0 (s.F 0)).adjugate * dropIndex 0 (s.F i) := by
  let J := {k : I // k ≠ 0}
  let H (r : I) := dropIndex 0 (s.H r)
  let F (r : I) := dropIndex 0 (s.F r)
  let u := fun k : J => s.b k
  let v := fun k : J => s.c k
  have h (r : I) : F r = (d:ℤ) • H r - s.a r • vecMulVec u v := by
    unfold F
    rw [s.eqn]
    rfl
  have hb (r : I) (k l : J) : |(F r k l:ℝ)| ≤ (d:ℝ)*η := hf _ _ _
  apply border_small d s.hd _ _ _ he (hb 0) (hb i) (hb j)
    (border_divisibility _ _ _ _ u v _ _ _ _ _ _ (h 0) (h i) (h j))
  have hc : Fintype.card J+1 = Fintype.card I := by
    have hp : 0 < Fintype.card I := Fintype.card_pos
    unfold J
    rw [Fintype.card_subtype_compl (fun k : I => k = 0)]
    simp [Nat.sub_add_cancel hp]
  have hc' : (Fintype.card J:ℝ)+1 = Fintype.card I := by exact_mod_cast hc
  simpa only [hc,hc'] using hs

/-- If the zero slice is nonsingular and the three distinguished coordinates
are nonzero, the lifted slice ratios commute over the integers. -/
theorem commute {η : ℝ} (he : 0 < η)
    (hf : ∀ i j k, |(s.F i j k:ℝ)| ≤ (d:ℝ)*η)
    (hs : 2*(d:ℝ)*((Fintype.card I:ℝ)*η)^Fintype.card I < 1)
    (hdet : (s.H 0).det ≠ 0) (hy : s.y 0 ≠ 0) (hz : s.z 0 ≠ 0)
    (hw : (s.H 0 *ᵥ s.z) 0 ≠ 0) (i j : I) :
    s.transSlice i * s.transSlice j = s.transSlice j * s.transSlice i := by
  have hn := compression_nonsingular 0 (s.F 0) s.y hy (s.left 0) (s.kernel_unique hz hdet)
  apply s.transfer_commute hw
  exact compression_commute 0 _ _ _ _ _ s.y s.z _ hy hz (s.left 0) (s.left i) (s.left j)
    (s.right i) (s.right j) (s.transfer_base hw i) (s.transfer_base hw j)
    hn (s.compressed_commute he hf hs i j)

end TongWorld.ArithmeticCuts.SliceGrid
