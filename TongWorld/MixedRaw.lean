import TongWorld.FastFiveRaw

/-! # Packed mixed certificates

For different row and column blocks a,b the missing axis is 3−a−b.
Its slice is digit a+b−1, counted from the least significant digit.
The already visited columns of each axis occupy a block of n bits.
-/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.Mixed
open Packed

def mask (x y z a : Nat) : Nat :=
  if Nat.beq a 0 then x else if Nat.beq a 1 then y else z

def idx (w n s a b : Nat) :=
  Nat.mod (Wide.digit w s (Nat.sub (Nat.add a b) 1)) n

def off (w n x y z s v a i b : Nat) : Bool :=
  Nat.beq a b ||
    let col := Nat.mod (Nat.shiftRight v (Nat.mul n b)) (Nat.pow 2 n)
    let k := idx w n s a b
    Nat.beq (Nat.land col (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub n k) i)) 1)) 0 &&
      ((mask x y z a).testBit i ||
       (mask x y z (Nat.sub 3 (Nat.add a b))).testBit k ||
       Nat.beq (Nat.land col (mask x y z b)) col)

def pivot (w n x y z s a i b j : Nat) : Bool :=
  let k := idx w n s a b
  !(Nat.beq a b) && Nat.beq (Nat.succ (Nat.add (Nat.add k i) j)) n &&
    ((mask x y z a).testBit i || (mask x y z (Nat.sub 3 (Nat.add a b))).testBit k ||
      (mask x y z b).testBit j)

def walk (w n x y z s u l : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | t+1, v =>
    let e := Nat.mul 4 (Nat.sub (Nat.sub l 1) t)
    let a := Nat.mod (Wide.digit w u (Nat.add e 3)) 3
    let i := Nat.mod (Wide.digit w u (Nat.add e 2)) n
    let b := Nat.mod (Wide.digit w u (Nat.add e 1)) 3
    let j := Nat.mod (Wide.digit w u e) n
    pivot w n x y z s a i b j &&
      off w n x y z s v a i 0 && off w n x y z s v a i 1 && off w n x y z s v a i 2 &&
      walk w n x y z s u l t (Nat.lor v (Nat.pow 2 (Nat.add (Nat.mul n b) j)))

def check (w n r : Nat) (v : RawRecord) : Bool :=
  walk w n v.1.1 v.1.2.1 v.1.2.2 v.2.1 v.2.2 (r+r) (r+r) 0

def check32 := check 5

end TongWorld.ArithmeticCuts.TriCut.HexCert.Mixed
