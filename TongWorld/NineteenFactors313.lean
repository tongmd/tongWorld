import TongWorld.QuickStride

/-! # Factored masks for the 3-pivot test at minor size 26 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
open Quick

def labels : List ℕ := [1, 2, 4, 8, 16, 32, 64, 640, 1152, 1280, 1536, 2176, 2304, 2560, 4224, 4352, 4608, 8320, 8448, 8704, 16512, 16640, 32896, 33024, 49664, 65792, 82432, 98816, 131200, 131328, 147968, 164352, 197120, 262272, 262912, 279040, 295424, 328192, 393728]

private theorem nonempty : 0 < labels.length := by decide +kernel

def a0 : Factor labels := strided nonempty 0 0x7fffffffff (by decide +kernel)
def a1 : Factor labels := strided nonempty 1 0x1 (by decide +kernel)
def a2 : Factor labels := strided nonempty 2 0x2 (by decide +kernel)
def a4 : Factor labels := strided nonempty 4 0x4 (by decide +kernel)
def a8 : Factor labels := strided nonempty 8 0x8 (by decide +kernel)
def a16 : Factor labels := strided nonempty 16 0x10 (by decide +kernel)
def a32 : Factor labels := strided nonempty 32 0x20 (by decide +kernel)
def a64 : Factor labels := strided nonempty 64 0x40 (by decide +kernel)
def a128 : Factor labels := strided nonempty 128 0x210524980 (by decide +kernel)
def a256 : Factor labels := strided nonempty 256 0x422a49200 (by decide +kernel)
def a512 : Factor labels := strided nonempty 512 0x7dcd092480 (by decide +kernel)
def a640 : Factor labels := strided nonempty 640 0x80 (by decide +kernel)
def a1024 : Factor labels := strided nonempty 1024 0x700 (by decide +kernel)
def a1152 : Factor labels := strided nonempty 1152 0x100 (by decide +kernel)
def a1280 : Factor labels := strided nonempty 1280 0x200 (by decide +kernel)
def a1536 : Factor labels := strided nonempty 1536 0x400 (by decide +kernel)
def a2048 : Factor labels := strided nonempty 2048 0x3800 (by decide +kernel)
def a2176 : Factor labels := strided nonempty 2176 0x800 (by decide +kernel)
def a2304 : Factor labels := strided nonempty 2304 0x1000 (by decide +kernel)
def a2560 : Factor labels := strided nonempty 2560 0x2000 (by decide +kernel)
def a4096 : Factor labels := strided nonempty 4096 0x1c000 (by decide +kernel)
def a4352 : Factor labels := strided nonempty 4352 0x8000 (by decide +kernel)
def a4608 : Factor labels := strided nonempty 4608 0x10000 (by decide +kernel)
def a8192 : Factor labels := strided nonempty 8192 0xe0000 (by decide +kernel)
def a8448 : Factor labels := strided nonempty 8448 0x40000 (by decide +kernel)
def a8704 : Factor labels := strided nonempty 8704 0x80000 (by decide +kernel)
def a16384 : Factor labels := strided nonempty 16384 0x845300000 (by decide +kernel)
def a16640 : Factor labels := strided nonempty 16640 0x200000 (by decide +kernel)
def a16896 : Factor labels := strided nonempty 16896 0x845000000 (by decide +kernel)
def a32768 : Factor labels := strided nonempty 32768 0x1089c00000 (by decide +kernel)
def a33024 : Factor labels := strided nonempty 33024 0x800000 (by decide +kernel)
def a33280 : Factor labels := strided nonempty 33280 0x1089000000 (by decide +kernel)
def a49664 : Factor labels := strided nonempty 49664 0x1000000 (by decide +kernel)
def a65536 : Factor labels := strided nonempty 65536 0x210e000000 (by decide +kernel)
def a65792 : Factor labels := strided nonempty 65792 0x2000000 (by decide +kernel)
def a66048 : Factor labels := strided nonempty 66048 0x210c000000 (by decide +kernel)
def a82432 : Factor labels := strided nonempty 82432 0x4000000 (by decide +kernel)
def a98816 : Factor labels := strided nonempty 98816 0x8000000 (by decide +kernel)
def a131072 : Factor labels := strided nonempty 131072 0x41f0000000 (by decide +kernel)
def a131328 : Factor labels := strided nonempty 131328 0x20000000 (by decide +kernel)
def a131584 : Factor labels := strided nonempty 131584 0x41c0000000 (by decide +kernel)
def a147968 : Factor labels := strided nonempty 147968 0x40000000 (by decide +kernel)
def a197120 : Factor labels := strided nonempty 197120 0x100000000 (by decide +kernel)
def a262144 : Factor labels := strided nonempty 262144 0x7e00000000 (by decide +kernel)
def a262912 : Factor labels := strided nonempty 262912 0x400000000 (by decide +kernel)
def a278528 : Factor labels := strided nonempty 278528 0x800000000 (by decide +kernel)
def a279040 : Factor labels := strided nonempty 279040 0x800000000 (by decide +kernel)
def a294912 : Factor labels := strided nonempty 294912 0x1000000000 (by decide +kernel)
def a327680 : Factor labels := strided nonempty 327680 0x2000000000 (by decide +kernel)
def a328192 : Factor labels := strided nonempty 328192 0x2000000000 (by decide +kernel)
def a393728 : Factor labels := strided nonempty 393728 0x4000000000 (by decide +kernel)

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q313
