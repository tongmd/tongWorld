import TongWorld.SixteenCover210
import TongWorld.FastHexBank210

namespace TongWorld.ArithmeticCuts.TriCut.Q210

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32000 in
theorem bank_coverage : RowsCover labels (HexCert.Bank210.records.map Prod.fst) := by
  have he : chunks.flatten.map Quick.keys = HexCert.Bank210.records.map Prod.fst := by
    decide +kernel
  rw [← he]
  exact coverage

end TongWorld.ArithmeticCuts.TriCut.Q210
