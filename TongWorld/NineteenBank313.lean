import TongWorld.NineteenCover313
import TongWorld.NineteenFive313
import TongWorld.NineteenMixed313
import TongWorld.TriBoth

/-! # Connecting minor records to the 3-pivot test at minor size 26 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
open Quick Quick.Grouped

open HexCert

theorem bank_coverage :
    RowsCover labels (both NineteenFive313.records ++ both NineteenMixed313.records) := by
  have he : table.entries = both NineteenFive313.records ++ both NineteenMixed313.records := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
