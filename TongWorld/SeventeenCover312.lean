import TongWorld.SeventeenLinks312

/-! # Coverage for the 3-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 4, 8, 16, 32, 320, 576, 640, 768, 1088, 1152, 1280, 2176, 2304, 4160] := by
  unfold Checked
  decide +kernel

private theorem check16 : Checked batches [4224, 8256, 8320, 12544, 16448, 16512, 20736, 24832, 32832, 32896, 37120, 41216, 49408, 65600, 65920, 69888] := by
  unfold Checked
  decide +kernel

private theorem check32 : Checked batches [73984, 82176, 98560] := by
  unfold Checked
  decide +kernel

theorem coverage : RowsCover labels table.entries := by
  apply covers linked
  exact finish_check (merge check0 (merge check16 check32)) (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
