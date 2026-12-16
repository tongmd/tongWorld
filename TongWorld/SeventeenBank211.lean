import TongWorld.SeventeenCover211
import TongWorld.FastFiveBank211
import TongWorld.FastMixedBank211
import TongWorld.TriBoth

/-! # Connecting minor records to the 2-pivot test at minor size 22 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
open Quick Quick.Grouped

open HexCert

theorem bank_coverage :
    RowsCover labels (both FiveBank211.records ++ both MixedBank211.records) := by
  have he : table.entries = both FiveBank211.records ++ both MixedBank211.records := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
