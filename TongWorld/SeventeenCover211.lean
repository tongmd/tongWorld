import TongWorld.SeventeenLinks211

/-! # Coverage for the 2-pivot test at minor size 22 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 4, 8, 16, 32, 64, 384, 640, 768, 1152, 1280, 2176, 2304, 4224, 4352] := by
  unfold Checked
  decide +kernel

private theorem check16 : Checked batches [8320, 8448, 16512, 16640, 32896, 33024, 65664, 65792] := by
  unfold Checked
  decide +kernel

theorem coverage : RowsCover labels table.entries := by
  apply covers linked
  exact finish_check (merge check0 check16) (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
