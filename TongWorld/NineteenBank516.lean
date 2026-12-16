import TongWorld.NineteenCorners
import TongWorld.NineteenLate
import TongWorld.NineteenLowCover516
import TongWorld.NineteenWideCover516
import TongWorld.NineteenSlimCover516
import TongWorld.NineteenFive516
import TongWorld.NineteenMixed516
import TongWorld.FastFiveBoth
import TongWorld.MixedCertify
import TongWorld.LowMasks

/-! # Connecting the five-pivot certificates to the asymmetric rank test -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516
open HexCert

set_option Elab.async false
set_option maxHeartbeats 240000000
set_option maxRecDepth 160000

def bank : List Label :=
  both NineteenFive516.records ++ both NineteenMixed516.records ++ exceptional

/-- Check the two halves separately so that equality on a long list
does not require a deep chain of recursive kernel reductions. -/
private theorem indexed : table.entries = bank := by
  have left : table.entries.take 3500 = bank.take 3500 := by decide +kernel
  have right : table.entries.drop 3500 = bank.drop 3500 := by decide +kernel
  calc
    table.entries = _ := (List.take_append_drop 3500 table.entries).symm
    _ = bank.take 3500 ++ bank.drop 3500 := by rw [left,right]
    _ = bank := List.take_append_drop 3500 bank

theorem select_five_critical : MaskArray.Covers 19 5 10 Low.labels := by
  decide +kernel

variable {K : Type*} [Field K] {A : Table 19 K}

private theorem low_cases (ha : Small 14 A) (hl : LowModes 10 A) : UsesSome bank A := by
  have pick := fun {T : Table 19 K} (hr : (flat T).rank ≤ 14) =>
    MaskArray.select select_five_critical (by decide) hr
  rw [← indexed]
  exact rect_row_dispatch Low.coverage (pick ha.1 hl.1) (pick ha.2.1 hl.2.1) (pick ha.2.2 hl.2.2)

private theorem wide_cases (ha : Small 14 A) (hu : Upper A) (hl : LowPair 10 A) :
    UsesSome bank A := by
  by_cases ht : LowAt 10 (turn (turn A))
  · exact low_cases ha ⟨hl.1,hl.2,ht⟩
  have hz := late_pick_five (upper_pick_five ha.2.2 hu.2.2).1 ht
  have hx := (upper_pick_five ha.1 hu.1).2.1 hl.1
  have hy := (upper_pick_five ha.2.1 hu.2.1).2.1 hl.2
  rw [← indexed]
  obtain ⟨m,hm,h₁|h₂|h₃⟩ := rect_row_dispatch Wide.coverage hz hx hy
  · exact ⟨m,hm,.inr (.inr h₁)⟩
  · exact ⟨m,hm,.inl h₂⟩
  exact ⟨m,hm,.inr (.inl h₃)⟩

private theorem slim_cases (ha : Small 14 A) (hu : Upper A)
    (hx : tailDim A 15 ≤ 1) (hy : tailDim (turn A) 15 ≤ 1)
    (hz : tailDim (turn (turn A)) 15 ≤ 1) : UsesSome bank A := by
  rw [← indexed]
  exact rect_row_dispatch Slim.coverage
    ((upper_pick_five ha.1 hu.1).2.2 hx) ((upper_pick_five ha.2.1 hu.2.1).2.2 hy)
    ((upper_pick_five ha.2.2 hu.2.2).2.2 hz)

theorem checked_five (K : Type*) [Field K] : Checks 14 15 bank K := by
  refine ⟨?_,low_cases,wide_cases,slim_cases⟩
  intro m hm
  rcases List.mem_append.mp hm with hm|hm
  · intro A B h hu
    rcases List.mem_append.mp hm with ho|hx
    · have ht := chain_detect h (Packed.certified32_both NineteenFive516.checked ho) hu
      exact .inl (.inl ht.poly)
    exact .inl (.inr (mixed_detect h (Mixed.certified32_both NineteenMixed516.checked hx) hu))
  exact handle_five K hm

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516
