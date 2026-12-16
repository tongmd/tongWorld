import TongWorld.NineteenWideLinks415

/-! # Coverage of the wide cases with 4 pivots -/

set_option Elab.async false
set_option maxRecDepth 160000
set_option maxHeartbeats 190000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Wide
open Quick Quick.Grouped

private theorem check0 : Checked batches [30720, 47104, 55296, 59392, 61440, 79872, 88064, 92160, 94208, 104448, 108544, 110592, 116736, 118784, 122880, 145408, 153600, 157696, 159744, 169984, 174080, 176128, 182272, 184320, 188416, 202752, 206848, 208896, 215040, 217088, 221184, 231424, 233472, 237568, 245760, 276480] := by
  unfold Checked
  decide +kernel

private theorem check36 : Checked batches [284672, 288768, 290816, 301056, 305152, 307200, 313344, 315392, 319488, 333824, 337920, 339968, 346112, 348160, 352256, 362496, 364544, 368640, 376832, 399360, 403456, 405504, 411648, 413696, 417792, 428032, 430080, 434176, 442368, 460800, 462848, 466944, 475136, 491520] := by
  unfold Checked
  decide +kernel

theorem coverage : RectRowsCover lateCodes early early table.entries := by
  apply covers_rect linked
  have hh := (merge check0 check36)
  exact hh

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q415.Wide
