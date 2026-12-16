import TongWorld.SeventeenLinks615

/-! # Coverage for the 6-pivot test at minor size 30 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q615
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 4, 208, 392, 520, 848, 1288, 1312, 1568, 1920, 2160, 2496, 2720, 3216, 3264] := by
  unfold Checked
  decide +kernel

private theorem check16 : Checked batches [4136, 4512, 6208, 6672, 8240, 8272, 8288, 8336, 9984, 10248, 12352, 13440, 14592, 16392, 16400, 16832] := by
  unfold Checked
  decide +kernel

private theorem check32 : Checked batches [19200, 19584, 20544, 24608, 25152, 25856, 28800, 32784, 32864, 33984, 34560, 34976, 35456, 36896, 37056, 38016] := by
  unfold Checked
  decide +kernel

private theorem check48 : Checked batches [39168, 41728, 42048, 42112, 43136, 50048, 51264, 65544, 65952, 67136, 68352, 68864, 69120, 69664, 70400, 70672] := by
  unfold Checked
  decide +kernel

private theorem check64 : Checked batches [70912, 71808, 73760, 73920, 75840, 81952, 83072, 84224, 84608, 86272, 90496, 99200, 110720, 115008, 115328] := by
  unfold Checked
  decide +kernel

theorem coverage : RowsCover labels table.entries := by
  apply covers linked
  exact finish_check (merge (merge check0 check16) (merge check32 (merge check48 check64))) (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q615
