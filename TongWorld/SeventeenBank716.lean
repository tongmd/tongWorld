import TongWorld.SeventeenCover716
import TongWorld.FastFiveBank716
import TongWorld.FastMixedBank716
import TongWorld.TriBoth

/-! # Connecting minor records to the 7-pivot test at minor size 32 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q716
open Quick Quick.Grouped

open HexCert

theorem bank_coverage :
    RowsCover labels (both FiveBank716.records ++ both MixedBank716.records) := by
  have he : table.entries = both FiveBank716.records ++ both MixedBank716.records := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q716
