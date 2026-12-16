import TongWorld.SixteenFactors210
import TongWorld.QuickChunk
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 50000000
namespace TongWorld.ArithmeticCuts.TriCut.Q210
open Quick

private def t0 : List (Tile labels) := [
(a1,a0,a0),
(a2,a0,a0),
(a4,a0,a0),
(a8,a0,a0),
(a16,a0,a0),
(a32,a0,a0),
(a64,a0,a0),
(a384,a128,a128),
(a32896,a128,a128),
(a128,a4096,a0),
(a128,a2048,a0),
(a128,a8192,a0),
(a128,a16384,a0),
(a128,a1024,a0),
(a128,a512,a0) ]
def chunks : List (List (Tile labels)) := [t0]
