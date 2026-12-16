import TongWorld.SixteenTiles210
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 50000000
namespace TongWorld.ArithmeticCuts.TriCut.Q210
open Quick

private theorem check0 : Covered chunks [1, 2] := by
  unfold Covered
  decide +kernel
private theorem check2 : Covered chunks [4, 8] := by
  unfold Covered
  decide +kernel
private theorem check4 : Covered chunks [16, 32] := by
  unfold Covered
  decide +kernel
private theorem check6 : Covered chunks [64, 384] := by
  unfold Covered
  decide +kernel
private theorem check8 : Covered chunks [640, 1152] := by
  unfold Covered
  decide +kernel
private theorem check10 : Covered chunks [2176, 4224] := by
  unfold Covered
  decide +kernel
private theorem check12 : Covered chunks [8320, 16512] := by
  unfold Covered
  decide +kernel
private theorem check14 : Covered chunks [32896] := by
  unfold Covered
  decide +kernel
theorem coverage : RowsCover labels (chunks.flatten.map keys) := by
  exact Quick.finish (Quick.join (Quick.join (Quick.join check0 check2) (Quick.join check4 check6)) (Quick.join (Quick.join check8 check10) (Quick.join check12 check14))) (by decide +kernel)
