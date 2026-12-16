import TongWorld.NineteenLowLinks516

/-! # Coverage of the low cases with 5 pivots -/

set_option Elab.async false
set_option maxRecDepth 160000
set_option maxHeartbeats 190000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516.Low
open Quick Quick.Grouped

private theorem check0 : Checked batches [1, 2, 4, 8, 48, 144, 224, 272, 800, 960, 1040, 2064, 2208, 2368, 2624, 2944, 3136, 3456, 3712, 3840, 4384, 4640, 5184, 5504, 6176, 6208, 9248, 9280, 9856, 9984, 12608, 12864, 13056, 14464, 15360, 16544] := by
  unfold Checked
  decide +kernel

private theorem check36 : Checked batches [16576, 16704, 16928, 17280, 19200, 19712, 20496, 21760, 22016, 22784, 23040, 23552, 24640, 24704, 26880, 27648, 32784, 32800, 33088, 34432, 36992, 38400, 39168, 41088, 43520, 44032, 45312, 49216, 49280, 50688, 53504, 57856, 58368, 65552, 65568, 65728] := by
  unfold Checked
  decide +kernel

private theorem check72 : Checked batches [66432, 67136, 68864, 69120, 69760, 70400, 72192, 73856, 74496, 76032, 78336, 78848, 82048, 83456, 84480, 86528, 90368, 98368, 98432, 100096, 100864, 103424, 107520, 114944, 115712, 131088, 131104, 131264, 132672, 132992, 133504, 134272, 135936, 136448, 136704, 137344] := by
  unfold Checked
  decide +kernel

private theorem check108 : Checked batches [139328, 139392, 140032, 140544, 140800, 141568, 141824, 144384, 147520, 147584, 148736, 149760, 150016, 151808, 156160, 163968, 164608, 165376, 166144, 168448, 168960, 172288, 172544, 181248, 196672, 196992, 197248, 198400, 199424, 199680, 200960, 205824, 213248, 218112, 230656, 246272] := by
  unfold Checked
  decide +kernel

private theorem check144 : Checked batches [262160, 262848, 262976, 263200, 263488, 264064, 266624, 266880, 267392, 267776, 268544, 268800, 269312, 270368, 270400, 270720, 272896, 273408, 274688, 274944, 278560, 279680, 280064, 280704, 281600, 283136, 283648, 286976, 287744, 294976, 295296, 295552, 296704, 297216, 297984, 299264] := by
  unfold Checked
  decide +kernel

private theorem check180 : Checked batches [303616, 304128, 311552, 311808, 327744, 328064, 329344, 329472, 329856, 330496, 332288, 332800, 336128, 336384, 344320, 361216, 361728, 361984, 394112, 394624, 394880, 395008, 395904, 396032, 396544, 396800, 397376, 410368, 427264, 428544, 459520, 459904, 460032, 460288, 461056, 461312] := by
  unfold Checked
  decide +kernel

private theorem check216 : Checked batches [475648, 476160, 491776, 492032, 492544] := by
  unfold Checked
  decide +kernel

theorem coverage : RectRowsCover labels labels labels table.entries := by
  apply covers_rect linked
  have hh := (merge (merge check0 (merge check36 check72)) (merge (merge check108 check144) (merge check180 check216)))
  exact hh

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q516.Low
