import TongWorld.NineteenCover212
import TongWorld.NineteenFive212
import TongWorld.NineteenMixed212
import TongWorld.TriBoth

/-! # Connecting minor records to the 2-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
open Quick Quick.Grouped

open HexCert

theorem bank_coverage :
    RowsCover labels (both NineteenFive212.records ++ both NineteenMixed212.records) := by
  have he : table.entries = both NineteenFive212.records ++ both NineteenMixed212.records := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
