import TongWorld.NineteenLinks212

/-! # Coverage for the 2-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 4, 8, 16, 32, 64, 128, 768, 1280] := by
  unfold Checked
  decide +kernel

private theorem check10 : Checked batches [1536, 2304, 2560, 4352, 4608, 8448, 8704, 16640, 16896, 33024] := by
  unfold Checked
  decide +kernel

private theorem check20 : Checked batches [33280, 65792, 66048, 131328, 131584, 262400, 262656] := by
  unfold Checked
  decide +kernel

theorem coverage : RowsCover labels table.entries := by
  apply covers linked
  exact finish_check (merge check0 (merge check10 check20)) (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
