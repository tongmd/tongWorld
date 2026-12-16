import TongWorld.SeventeenIndex615
import TongWorld.SeventeenGroups615

/-! # Group indices for the 6-pivot test at minor size 30 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q615
open Quick Quick.Grouped

theorem linked : batches.all (source table) = true := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q615
