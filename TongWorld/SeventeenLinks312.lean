import TongWorld.SeventeenIndex312
import TongWorld.SeventeenGroups312

/-! # Group indices for the 3-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
open Quick Quick.Grouped

theorem linked : batches.all (source table) = true := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
