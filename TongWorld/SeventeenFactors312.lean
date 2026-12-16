import TongWorld.QuickStride

/-! # Factored masks for the 3-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
open Quick

def labels : List ℕ := [1, 2, 4, 8, 16, 32, 320, 576, 640, 768, 1088, 1152, 1280, 2176, 2304, 4160, 4224, 8256, 8320, 12544, 16448, 16512, 20736, 24832, 32832, 32896, 37120, 41216, 49408, 65600, 65920, 69888, 73984, 82176, 98560]

private theorem nonempty : 0 < labels.length := by decide +kernel

def a0 : Factor labels := strided nonempty 0 0x7ffffffff (by decide +kernel)
def a1 : Factor labels := strided nonempty 1 0x1 (by decide +kernel)
def a2 : Factor labels := strided nonempty 2 0x2 (by decide +kernel)
def a4 : Factor labels := strided nonempty 4 0x4 (by decide +kernel)
def a8 : Factor labels := strided nonempty 8 0x8 (by decide +kernel)
def a16 : Factor labels := strided nonempty 16 0x10 (by decide +kernel)
def a32 : Factor labels := strided nonempty 32 0x20 (by decide +kernel)
def a64 : Factor labels := strided nonempty 64 0x211284c0 (by decide +kernel)
def a128 : Factor labels := strided nonempty 128 0x42252900 (by decide +kernel)
def a256 : Factor labels := strided nonempty 256 0x7dcc85240 (by decide +kernel)
def a320 : Factor labels := strided nonempty 320 0x40 (by decide +kernel)
def a512 : Factor labels := strided nonempty 512 0x380 (by decide +kernel)
def a576 : Factor labels := strided nonempty 576 0x80 (by decide +kernel)
def a640 : Factor labels := strided nonempty 640 0x100 (by decide +kernel)
def a768 : Factor labels := strided nonempty 768 0x200 (by decide +kernel)
def a1024 : Factor labels := strided nonempty 1024 0x1c00 (by decide +kernel)
def a1088 : Factor labels := strided nonempty 1088 0x400 (by decide +kernel)
def a1152 : Factor labels := strided nonempty 1152 0x800 (by decide +kernel)
def a1280 : Factor labels := strided nonempty 1280 0x1000 (by decide +kernel)
def a2048 : Factor labels := strided nonempty 2048 0x6000 (by decide +kernel)
def a2176 : Factor labels := strided nonempty 2176 0x2000 (by decide +kernel)
def a2304 : Factor labels := strided nonempty 2304 0x4000 (by decide +kernel)
def a4096 : Factor labels := strided nonempty 4096 0x84498000 (by decide +kernel)
def a4224 : Factor labels := strided nonempty 4224 0x10000 (by decide +kernel)
def a4352 : Factor labels := strided nonempty 4352 0x84480000 (by decide +kernel)
def a8192 : Factor labels := strided nonempty 8192 0x1088e0000 (by decide +kernel)
def a8320 : Factor labels := strided nonempty 8320 0x40000 (by decide +kernel)
def a8448 : Factor labels := strided nonempty 8448 0x108880000 (by decide +kernel)
def a12544 : Factor labels := strided nonempty 12544 0x80000 (by decide +kernel)
def a16384 : Factor labels := strided nonempty 16384 0x210f00000 (by decide +kernel)
def a16512 : Factor labels := strided nonempty 16512 0x200000 (by decide +kernel)
def a16640 : Factor labels := strided nonempty 16640 0x210c00000 (by decide +kernel)
def a20736 : Factor labels := strided nonempty 20736 0x400000 (by decide +kernel)
def a24832 : Factor labels := strided nonempty 24832 0x800000 (by decide +kernel)
def a32768 : Factor labels := strided nonempty 32768 0x41f000000 (by decide +kernel)
def a32896 : Factor labels := strided nonempty 32896 0x2000000 (by decide +kernel)
def a33024 : Factor labels := strided nonempty 33024 0x41c000000 (by decide +kernel)
def a65536 : Factor labels := strided nonempty 65536 0x7e0000000 (by decide +kernel)
def a65920 : Factor labels := strided nonempty 65920 0x40000000 (by decide +kernel)
def a69632 : Factor labels := strided nonempty 69632 0x80000000 (by decide +kernel)
def a73728 : Factor labels := strided nonempty 73728 0x100000000 (by decide +kernel)
def a81920 : Factor labels := strided nonempty 81920 0x200000000 (by decide +kernel)
def a98560 : Factor labels := strided nonempty 98560 0x400000000 (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q312
