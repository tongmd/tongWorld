import TongWorld.KleinPairing

/-! # Primitive common directions for the four Klein shifts -/

namespace TongWorld.ArithmeticCuts
open Matrix

/-- Every Klein translation is its own inverse. -/
theorem klein_shift_transpose (H : KleinLabel → Matrix KleinLabel KleinLabel ℤ)
    (hh : ∀ i j k, (H i j k : ZMod 2) = if i+j=k then 1 else 0) :
    ∀ i j k, ((H i)ᵀ j k : ZMod 2) = if i+j=k then 1 else 0 := by
  have hs : ∀ i j k : KleinLabel, i+k=j ↔ i+j=k := by decide
  intro i j k
  rw [transpose_apply,hh,if_congr (hs i j k) rfl rfl]

/-- A primitive vector whose images under the lifts are collinear
reduces to the all-ones vector over the two-element field. -/
theorem klein_shift_parity (H : KleinLabel → Matrix KleinLabel KleinLabel ℤ)
    (v : KleinLabel → ℤ) (hv : ∃ u : KleinLabel → ℤ, (∑ i, u i * v i) = 1)
    (hh : ∀ i j k, (H i j k : ZMod 2) = if i+j=k then 1 else 0)
    (hcross : ∀ i k l, ((H i) *ᵥ v) k * ((H 0) *ᵥ v) l =
      ((H 0) *ᵥ v) k * ((H i) *ᵥ v) l) : ∀ i, (v i : ZMod 2) = 1 := by
  obtain ⟨u,hu⟩ := hv
  have hn : ∃ i, (v i : ZMod 2) ≠ 0 := by
    by_contra! hz
    have h := congrArg (Int.cast : ℤ → ZMod 2) hu
    simp [hz] at h
  obtain ⟨s,hs⟩ := hn
  have hmul (i k : KleinLabel) : ((H i *ᵥ v) k : ZMod 2) = v (i+k) := by
    simp [mulVec,dotProduct,hh,ite_mul]
  have hinv : ∀ i j : KleinLabel, i+j+j=i := by decide
  intro i
  have he := congrArg (Int.cast : ℤ → ZMod 2) (hcross (s+i) i s)
  have hsi : s+i+s = i := by rw [add_comm s i,hinv]
  simp only [Int.cast_mul,hmul,hinv,zero_add,hsi] at he
  exact (show ∀ x y : ZMod 2, x ≠ 0 → x*x = y*y → y = 1 by decide) _ _ hs he

end TongWorld.ArithmeticCuts
