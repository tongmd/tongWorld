import TongWorld.NineteenCover818
import TongWorld.NineteenFive818
import TongWorld.NineteenMixed818
import TongWorld.TriBoth

/-! # Connecting minor records to the 8-pivot test at minor size 36 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q818
open Quick Quick.Grouped

open HexCert

theorem bank_coverage :
    RowsCover labels (both NineteenFive818.records ++ both NineteenMixed818.records) := by
  have he : table.entries = both NineteenFive818.records ++ both NineteenMixed818.records := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q818
