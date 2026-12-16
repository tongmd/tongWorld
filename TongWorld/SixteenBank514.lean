import TongWorld.SixteenCover514
import TongWorld.FastHexBank514
import TongWorld.QuickSubset

namespace TongWorld.ArithmeticCuts.TriCut.Q514

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem bank_coverage : RowsCover labels (HexCert.Bank514.records.map Prod.fst) := by
  refine Quick.low_prefix (k:=3115) ?_ coverage
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Q514
