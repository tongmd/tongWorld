import TongWorld.FastHexRaw

/-! # Triangular minor certificates with a variable digit width

The record format and order are the same as in `FastHexRaw`. Five-bit
digits give labels 0 through 31. The integers may be written in hex.
The rightmost group is the last diagonal entry and is checked first.
-/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.Packed

namespace Wide

def digit (w u i : Nat) := Nat.mod (Nat.shiftRight u (Nat.mul w i)) (Nat.pow 2 w)

def idx (w n s a b : Nat) := Nat.mod (digit w s (Nat.sub 2 (Nat.mod (Nat.add a b) 3))) n

def off (w n x y z s v a i b : Nat) : Bool :=
  Nat.beq a b ||
    let col := Nat.mod (Nat.shiftRight v (Nat.mul n b)) (Nat.pow 2 n)
    let k := idx w n s a b
    Nat.beq (Nat.land col (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub n k) i)) 1)) 0 &&
      (x.testBit k || y.testBit i || Nat.beq (Nat.land col z) col)

def pivot (w n x y z s a i b j : Nat) : Bool :=
  let k := idx w n s a b
  !(Nat.beq a b) && Nat.beq (Nat.succ (Nat.add (Nat.add k i) j)) n &&
    (x.testBit k || y.testBit i || z.testBit j)

def walk (w n x y z s u l : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | t+1, v =>
    let e := Nat.mul 4 (Nat.sub (Nat.sub l 1) t)
    let a := Nat.mod (digit w u (Nat.add e 3)) 3
    let i := Nat.mod (digit w u (Nat.add e 2)) n
    let b := Nat.mod (digit w u (Nat.add e 1)) 3
    let j := Nat.mod (digit w u e) n
    pivot w n x y z s a i b j &&
      off w n x y z s v a i 0 && off w n x y z s v a i 1 && off w n x y z s v a i 2 &&
      walk w n x y z s u l t (Nat.lor v (Nat.pow 2 (Nat.add (Nat.mul n b) j)))

def check (w n r : Nat) (v : RawRecord) : Bool :=
  walk w n v.1.1 v.1.2.1 v.1.2.2 v.2.1 v.2.2 (r+r) (r+r) 0

end Wide

def check32 := Wide.check 5

end TongWorld.ArithmeticCuts.TriCut.HexCert.Packed
