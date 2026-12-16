import TongWorld.NineteenCorners
import TongWorld.NineteenLate
import TongWorld.NineteenLowCover415
import TongWorld.NineteenWideCover415
import TongWorld.NineteenSlimCover415
import TongWorld.NineteenFive415
import TongWorld.NineteenMixed415
import TongWorld.FastFiveBoth
import TongWorld.MixedCertify
import TongWorld.LowMasks

/-! # Connecting the four-pivot certificates to the asymmetric rank test -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415
open HexCert

set_option Elab.async false
set_option maxHeartbeats 240000000
set_option maxRecDepth 160000

def bank : List Label :=
  both NineteenFive415.records ++ both NineteenMixed415.records ++ exceptional

private theorem indexed : table.entries = bank := by
  decide +kernel

theorem select_four_critical : MaskArray.Covers 19 4 10 Low.labels := by
  decide +kernel

variable {K : Type*} [Field K] {A : Table 19 K}

private theorem low_cases (ha : Small 15 A) (hl : LowModes 10 A) : UsesSome bank A := by
  have pick := fun {T : Table 19 K} (hr : (flat T).rank ≤ 15) =>
    MaskArray.select select_four_critical (by decide) hr
  rw [← indexed]
  exact rect_row_dispatch Low.coverage (pick ha.1 hl.1) (pick ha.2.1 hl.2.1) (pick ha.2.2 hl.2.2)

private theorem wide_cases (ha : Small 15 A) (hu : Upper A) (hl : LowPair 10 A) :
    UsesSome bank A := by
  by_cases ht : LowAt 10 (turn (turn A))
  · exact low_cases ha ⟨hl.1,hl.2,ht⟩
  have hz := late_pick_four (upper_pick_four ha.2.2 hu.2.2).1 ht
  have hx := (upper_pick_four ha.1 hu.1).2.1 hl.1
  have hy := (upper_pick_four ha.2.1 hu.2.1).2.1 hl.2
  rw [← indexed]
  obtain ⟨m,hm,h₁|h₂|h₃⟩ := rect_row_dispatch Wide.coverage hz hx hy
  · exact ⟨m,hm,.inr (.inr h₁)⟩
  · exact ⟨m,hm,.inl h₂⟩
  exact ⟨m,hm,.inr (.inl h₃)⟩

private theorem slim_cases (ha : Small 15 A) (hu : Upper A)
    (hx : tailDim A 14 ≤ 1) (hy : tailDim (turn A) 14 ≤ 1)
    (hz : tailDim (turn (turn A)) 14 ≤ 1) : UsesSome bank A := by
  rw [← indexed]
  exact rect_row_dispatch Slim.coverage
    ((upper_pick_four ha.1 hu.1).2.2 hx) ((upper_pick_four ha.2.1 hu.2.1).2.2 hy)
    ((upper_pick_four ha.2.2 hu.2.2).2.2 hz)

theorem checked_four (K : Type*) [Field K] : Checks 15 14 bank K := by
  refine ⟨?_,low_cases,wide_cases,slim_cases⟩
  intro m hm
  rcases List.mem_append.mp hm with hm|hm
  · intro A B h hu
    rcases List.mem_append.mp hm with ho|hx
    · have ht := chain_detect h (Packed.certified32_both NineteenFive415.checked ho) hu
      exact .inl (.inl ht.poly)
    exact .inl (.inr (mixed_detect h (Mixed.certified32_both NineteenMixed415.checked hx) hu))
  exact handle_four K hm

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415
