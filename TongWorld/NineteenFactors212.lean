import TongWorld.QuickStride

/-! # Factored masks for the 2-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
open Quick

def labels : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 768, 1280, 1536, 2304, 2560, 4352, 4608, 8448, 8704, 16640, 16896, 33024, 33280, 65792, 66048, 131328, 131584, 262400, 262656]

private theorem nonempty : 0 < labels.length := by decide +kernel

def a0 : Factor labels := strided nonempty 0 0x7ffffff (by decide +kernel)
def a1 : Factor labels := strided nonempty 1 0x1 (by decide +kernel)
def a2 : Factor labels := strided nonempty 2 0x2 (by decide +kernel)
def a4 : Factor labels := strided nonempty 4 0x4 (by decide +kernel)
def a8 : Factor labels := strided nonempty 8 0x8 (by decide +kernel)
def a16 : Factor labels := strided nonempty 16 0x10 (by decide +kernel)
def a32 : Factor labels := strided nonempty 32 0x20 (by decide +kernel)
def a64 : Factor labels := strided nonempty 64 0x40 (by decide +kernel)
def a128 : Factor labels := strided nonempty 128 0x80 (by decide +kernel)
def a256 : Factor labels := strided nonempty 256 0x2aaab00 (by decide +kernel)
def a512 : Factor labels := strided nonempty 512 0x5555500 (by decide +kernel)
def a768 : Factor labels := strided nonempty 768 0x100 (by decide +kernel)
def a1024 : Factor labels := strided nonempty 1024 0x600 (by decide +kernel)
def a1280 : Factor labels := strided nonempty 1280 0x200 (by decide +kernel)
def a1536 : Factor labels := strided nonempty 1536 0x400 (by decide +kernel)
def a2048 : Factor labels := strided nonempty 2048 0x1800 (by decide +kernel)
def a2560 : Factor labels := strided nonempty 2560 0x1000 (by decide +kernel)
def a4096 : Factor labels := strided nonempty 4096 0x6000 (by decide +kernel)
def a4608 : Factor labels := strided nonempty 4608 0x4000 (by decide +kernel)
def a8192 : Factor labels := strided nonempty 8192 0x18000 (by decide +kernel)
def a8704 : Factor labels := strided nonempty 8704 0x10000 (by decide +kernel)
def a16384 : Factor labels := strided nonempty 16384 0x60000 (by decide +kernel)
def a16896 : Factor labels := strided nonempty 16896 0x40000 (by decide +kernel)
def a32768 : Factor labels := strided nonempty 32768 0x180000 (by decide +kernel)
def a33280 : Factor labels := strided nonempty 33280 0x100000 (by decide +kernel)
def a65536 : Factor labels := strided nonempty 65536 0x600000 (by decide +kernel)
def a66048 : Factor labels := strided nonempty 66048 0x400000 (by decide +kernel)
def a131072 : Factor labels := strided nonempty 131072 0x1800000 (by decide +kernel)
def a131584 : Factor labels := strided nonempty 131584 0x1000000 (by decide +kernel)
def a262144 : Factor labels := strided nonempty 262144 0x6000000 (by decide +kernel)
def a262656 : Factor labels := strided nonempty 262656 0x4000000 (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
