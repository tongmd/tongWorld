import TongWorld.SixteenCover413
import TongWorld.FastHexBank413
import TongWorld.QuickSubset

namespace TongWorld.ArithmeticCuts.TriCut.Q413

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem bank_coverage : RowsCover labels (HexCert.Bank413.records.map Prod.fst) := by
  refine Quick.low_prefix (k:=1717) ?_ coverage
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Q413
