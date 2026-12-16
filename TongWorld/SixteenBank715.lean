import TongWorld.SixteenCover715
import TongWorld.FastHexBank715

namespace TongWorld.ArithmeticCuts.TriCut.Q715

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32000 in
theorem bank_coverage : RowsCover labels (HexCert.Bank715.records.map Prod.fst) := by
  have he : chunks.flatten.map Quick.keys = HexCert.Bank715.records.map Prod.fst := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Q715
