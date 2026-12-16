import TongWorld.SeventeenCover312
import TongWorld.FastFiveBank312
import TongWorld.FastMixedBank312
import TongWorld.TriBoth

/-! # Connecting minor records to the 3-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
open Quick Quick.Grouped

open HexCert

theorem bank_coverage :
    RowsCover labels (both FiveBank312.records ++ both MixedBank312.records) := by
  have he : table.entries = both FiveBank312.records ++ both MixedBank312.records := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
