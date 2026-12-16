import TongWorld.QuickStride

/-! # Factored masks for the 2-pivot test at minor size 22 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
open Quick

def labels : List ℕ := [1, 2, 4, 8, 16, 32, 64, 384, 640, 768, 1152, 1280, 2176, 2304, 4224, 4352, 8320, 8448, 16512, 16640, 32896, 33024, 65664, 65792]

private theorem nonempty : 0 < labels.length := by decide +kernel

def a0 : Factor labels := strided nonempty 0 0xffffff (by decide +kernel)
def a1 : Factor labels := strided nonempty 1 0x1 (by decide +kernel)
def a2 : Factor labels := strided nonempty 2 0x2 (by decide +kernel)
def a4 : Factor labels := strided nonempty 4 0x4 (by decide +kernel)
def a8 : Factor labels := strided nonempty 8 0x8 (by decide +kernel)
def a16 : Factor labels := strided nonempty 16 0x10 (by decide +kernel)
def a32 : Factor labels := strided nonempty 32 0x20 (by decide +kernel)
def a64 : Factor labels := strided nonempty 64 0x40 (by decide +kernel)
def a128 : Factor labels := strided nonempty 128 0x555580 (by decide +kernel)
def a256 : Factor labels := strided nonempty 256 0xaaaa80 (by decide +kernel)
def a384 : Factor labels := strided nonempty 384 0x80 (by decide +kernel)
def a512 : Factor labels := strided nonempty 512 0x300 (by decide +kernel)
def a640 : Factor labels := strided nonempty 640 0x100 (by decide +kernel)
def a768 : Factor labels := strided nonempty 768 0x200 (by decide +kernel)
def a1024 : Factor labels := strided nonempty 1024 0xc00 (by decide +kernel)
def a1280 : Factor labels := strided nonempty 1280 0x800 (by decide +kernel)
def a2048 : Factor labels := strided nonempty 2048 0x3000 (by decide +kernel)
def a2304 : Factor labels := strided nonempty 2304 0x2000 (by decide +kernel)
def a4096 : Factor labels := strided nonempty 4096 0xc000 (by decide +kernel)
def a4352 : Factor labels := strided nonempty 4352 0x8000 (by decide +kernel)
def a8192 : Factor labels := strided nonempty 8192 0x30000 (by decide +kernel)
def a8448 : Factor labels := strided nonempty 8448 0x20000 (by decide +kernel)
def a16384 : Factor labels := strided nonempty 16384 0xc0000 (by decide +kernel)
def a16640 : Factor labels := strided nonempty 16640 0x80000 (by decide +kernel)
def a32768 : Factor labels := strided nonempty 32768 0x300000 (by decide +kernel)
def a33024 : Factor labels := strided nonempty 33024 0x200000 (by decide +kernel)
def a65536 : Factor labels := strided nonempty 65536 0xc00000 (by decide +kernel)
def a65792 : Factor labels := strided nonempty 65792 0x800000 (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
