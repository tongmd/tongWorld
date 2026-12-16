import TongWorld.QuickCodes
/-! # Factored masks for the 2-pivot test at minor size 20 -/

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 50000000
namespace TongWorld.ArithmeticCuts.TriCut.Q210
open Quick

def labels : List ℕ := [1, 2, 4, 8, 16, 32, 64, 384, 640, 1152, 2176, 4224, 8320, 16512, 32896]
def a0 : Factor labels := coded 0 0x7fff (by decide +kernel)
def a1 : Factor labels := coded 1 0x1 (by decide +kernel)
def a2 : Factor labels := coded 2 0x2 (by decide +kernel)
def a4 : Factor labels := coded 4 0x4 (by decide +kernel)
def a8 : Factor labels := coded 8 0x8 (by decide +kernel)
def a16 : Factor labels := coded 16 0x10 (by decide +kernel)
def a32 : Factor labels := coded 32 0x20 (by decide +kernel)
def a64 : Factor labels := coded 64 0x40 (by decide +kernel)
def a128 : Factor labels := coded 128 0x7f80 (by decide +kernel)
def a384 : Factor labels := coded 384 0x80 (by decide +kernel)
def a512 : Factor labels := coded 512 0x100 (by decide +kernel)
def a1024 : Factor labels := coded 1024 0x200 (by decide +kernel)
def a2048 : Factor labels := coded 2048 0x400 (by decide +kernel)
def a4096 : Factor labels := coded 4096 0x800 (by decide +kernel)
def a8192 : Factor labels := coded 8192 0x1000 (by decide +kernel)
def a16384 : Factor labels := coded 16384 0x2000 (by decide +kernel)
def a32896 : Factor labels := coded 32896 0x4000 (by decide +kernel)
