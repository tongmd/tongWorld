import TongWorld.FourBank
import TongWorld.FourMasks

/-! # Rank four leaves a sixteen-row Koszul minor on eight labels -/

namespace TongWorld.ArithmeticCuts.TriCut
open Four
variable {K : Type*} [Field K] {A B : Table 8 K}

private theorem avoid : AvoidsFour 8 labels := by
  unfold AvoidsFour
  decide +kernel

/-- Only the three ranks of the first summand are needed. The other
summand has a square Koszul minor of size 16 in some cyclic ordering. -/
theorem four_detect (h : Splits A B)
    (ha : (flat A).rank ≤ 4) (hb : (flat (turn A)).rank ≤ 4)
    (hc : (flat (turn (turn A))).rank ≤ 4) :
    Detected 8 B ∨ Detected 8 (turn B) ∨ Detected 8 (turn (turn B)) :=
  four_masks (by decide) avoid Four.cover (fun _ h => bank_certified h) h ha hb hc

end TongWorld.ArithmeticCuts.TriCut
