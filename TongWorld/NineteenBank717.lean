import TongWorld.NineteenCover717
import TongWorld.NineteenFive717
import TongWorld.NineteenMixed717
import TongWorld.TriBoth

/-! # Connecting minor records to the 7-pivot test at minor size 34 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q717
open Quick Quick.Grouped

open HexCert

theorem bank_coverage :
    RowsCover labels (both NineteenFive717.records ++ both NineteenMixed717.records) := by
  have he : table.entries = both NineteenFive717.records ++ both NineteenMixed717.records := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q717
