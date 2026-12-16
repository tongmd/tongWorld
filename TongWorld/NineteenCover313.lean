import TongWorld.NineteenLinks313

/-! # Coverage for the 3-pivot test at minor size 26 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 4, 8, 16, 32, 64, 640, 1152, 1280] := by
  unfold Checked
  decide +kernel

private theorem check10 : Checked batches [1536, 2176, 2304, 2560, 4224, 4352, 4608, 8320, 8448, 8704] := by
  unfold Checked
  decide +kernel

private theorem check20 : Checked batches [16512, 16640, 32896, 33024, 49664, 65792, 82432, 98816, 131200, 131328] := by
  unfold Checked
  decide +kernel

private theorem check30 : Checked batches [147968, 164352, 197120, 262272, 262912, 279040, 295424, 328192, 393728] := by
  unfold Checked
  decide +kernel

theorem coverage : RowsCover labels table.entries := by
  apply covers linked
  exact finish_check (merge (merge check0 check10) (merge check20 check30)) (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
