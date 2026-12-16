import TongWorld.SeventeenIndex716
import TongWorld.SeventeenGroups716

/-! # Group indices for the 7-pivot test at minor size 32 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q716
open Quick Quick.Grouped

theorem linked : batches.all (source table) = true := by
  decide +kernel

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q716
