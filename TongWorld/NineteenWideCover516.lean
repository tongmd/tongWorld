import TongWorld.NineteenWideLinks516

/-! # Coverage of the wide cases with 5 pivots -/

set_option Elab.async false
set_option maxRecDepth 160000
set_option maxHeartbeats 190000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516.Wide
open Quick Quick.Grouped

private theorem check0 : Checked batches [63488, 96256, 112640, 120832, 124928, 126976, 161792, 178176, 186368, 190464, 192512, 210944, 219136, 223232, 225280, 235520, 239616, 241664, 247808, 249856, 253952, 292864, 309248, 317440, 321536, 323584, 342016, 350208, 354304, 356352, 366592, 370688, 372736, 378880, 380928, 385024] := by
  unfold Checked
  decide +kernel

private theorem check36 : Checked batches [407552, 415744, 419840, 421888, 432128, 436224, 438272, 444416, 446464, 450560, 464896, 468992, 471040, 477184, 479232, 483328, 493568, 495616, 499712, 507904] := by
  unfold Checked
  decide +kernel

theorem coverage : RectRowsCover lateCodes early early table.entries := by
  apply covers_rect linked
  have hh := (merge check0 check36)
  exact hh

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516.Wide
