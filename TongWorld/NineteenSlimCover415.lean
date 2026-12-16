import TongWorld.NineteenSlimLinks415

/-! # Coverage of the slim cases with 4 pivots -/

set_option Elab.async false
set_option maxRecDepth 160000
set_option maxHeartbeats 190000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Slim
open Quick Quick.Grouped

private theorem check0 : Checked batches [7680, 11776, 13824, 14848, 15360, 19968, 22016, 23040, 23552, 26112, 27136, 27648, 29184, 29696, 30720, 36352, 38400, 39424, 39936, 42496, 43520, 44032, 45568, 46080, 47104, 69120, 71168, 72192, 72704, 75264, 76288, 76800, 78336, 78848, 79872, 134656] := by
  unfold Checked
  decide +kernel

private theorem check36 : Checked batches [136704, 137728, 138240, 140800, 141824, 142336, 143872, 144384, 145408, 265728, 267776, 268800, 269312, 271872, 272896, 273408, 274944, 275456, 276480] := by
  unfold Checked
  decide +kernel

theorem coverage : RectRowsCover slim slim slim table.entries := by
  apply covers_rect linked
  have hh := (merge check0 check36)
  exact hh

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Slim
