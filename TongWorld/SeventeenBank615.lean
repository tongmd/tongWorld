import TongWorld.SeventeenCover615
import TongWorld.FastFiveBank615
import TongWorld.FastMixedBank615
import TongWorld.TriBoth

/-! # Connecting minor records to the 6-pivot test at minor size 30 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q615
open Quick Quick.Grouped

open HexCert

theorem bank_coverage :
    RowsCover labels (both FiveBank615.records ++ both MixedBank615.records) := by
  have he : table.entries = both FiveBank615.records ++ both MixedBank615.records := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q615
