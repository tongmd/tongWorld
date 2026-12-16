import TongWorld.SeventeenIndex211
import TongWorld.SeventeenGroups211

/-! # Group indices for the 2-pivot test at minor size 22 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
open Quick Quick.Grouped

theorem linked : batches.all (source table) = true := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
