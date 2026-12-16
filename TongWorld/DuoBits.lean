import Mathlib.Data.Nat.Bitwise

/-! # Bit tests for a matching of successful shifts

A word represents positions in a suffix of width m. A packet of five bits
holds one positive displacement. Zero introduces four more packets giving
the two displacements, the cut, and a propagation depth. Each successful
packet forces a different missing source position if no option is usable.
-/

namespace TongWorld.ArithmeticCuts.Pencil.Duo

def fills (m c z : ℕ) : Bool :=
  (z ||| (2^c-1)) % 2^m == 2^m-1

def flood (e d z : ℕ) : ℕ → ℕ
  | 0 => z
  | r+1 => flood e d (z ||| (e &&& (z >>> d)) ||| ((e &&& z) <<< d)) r

def paired (m u y a b c r : ℕ) : Bool :=
  c ≤ m-u && fills m c (flood ((y <<< a) &&& ((2^(m-c)-1) <<< c))
    (b-a) (y ||| ((2^m-1) <<< m)) r)

def alone (m u y a : ℕ) (tie : Bool) : Bool :=
  fills m (m-u) (y ||| (y <<< a)) ||
    (tie && a+1 == m && y.testBit 0 && !y.testBit (m-1))

def matching (m u y : ℕ) (tie : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | q+1, used, w =>
    if w % 32 = 0 then
      let a := w >>> 5 % 32
      let b := w >>> 10 % 32
      0 < a && a < b && b < m && !used.testBit a && !used.testBit b &&
        paired m u y a b (w >>> 15 % 32) (w >>> 20 % 32) &&
        matching m u y tie q (used ||| 2^a ||| 2^b) (w >>> 25)
    else
      let a := w % 32
      a < m && !used.testBit a && alone m u y a tie &&
        matching m u y tie q (used ||| 2^a) (w >>> 5)

/-- Scan the window from high to low. The number of remaining omissions
is bounded by h. Each internal node records the bit width of its first subtree. -/
def scan (m u q : ℕ) (tie : Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, y, w => matching m u y tie (q+1) 0 w
  | i+1, h, y, w =>
    if h = 0 then matching m u (y ||| (2^(i+1)-1)) tie (q+1) 0 w
    else if w % 2 = 1 then matching m u y tie (q+1) 0 (w >>> 1)
    else
      let k := w >>> 1 % 1048576
      scan m u q tie i h (y ||| 2^i) ((w >>> 21) % 2^k) &&
        scan m u q tie i (h-1) y (w >>> (21+k))

end TongWorld.ArithmeticCuts.Pencil.Duo
