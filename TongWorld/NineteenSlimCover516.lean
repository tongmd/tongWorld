import TongWorld.NineteenSlimLinks516

/-! # Coverage of the slim cases with 5 pivots -/

set_option Elab.async false
set_option maxRecDepth 160000
set_option maxHeartbeats 190000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516.Slim
open Quick Quick.Grouped

private theorem check0 : Checked batches [15872, 24064, 28160, 30208, 31232, 31744, 40448, 44544, 46592, 47616, 48128, 52736, 54784, 55808, 56320, 58880, 59904, 60416, 61952, 62464, 63488, 73216, 77312, 79360, 80384, 80896, 85504, 87552, 88576, 89088, 91648, 92672, 93184, 94720, 95232, 96256] := by
  unfold Checked
  decide +kernel

private theorem check36 : Checked batches [138752, 142848, 144896, 145920, 146432, 151040, 153088, 154112, 154624, 157184, 158208, 158720, 160256, 160768, 161792, 269824, 273920, 275968, 276992, 277504, 282112, 284160, 285184, 285696, 288256, 289280, 289792, 291328, 291840, 292864] := by
  unfold Checked
  decide +kernel

theorem coverage : RectRowsCover slim slim slim table.entries := by
  apply covers_rect linked
  have hh := (merge check0 check36)
  exact hh

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516.Slim
