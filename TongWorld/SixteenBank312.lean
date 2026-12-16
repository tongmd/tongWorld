import TongWorld.SixteenCover312
import TongWorld.FastHexBank312
import TongWorld.QuickSubset

namespace TongWorld.ArithmeticCuts.TriCut.Q312

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem bank_coverage : RowsCover labels (HexCert.Bank312.records.map Prod.fst) := by
  refine Quick.low_prefix (k:=636) ?_ coverage
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Q312
