/-! # Bit operations for hexadecimal minor certificates

This evaluator uses natural numbers only. Certificate banks can check
each chunk separately without importing linear algebra.
-/
namespace TongWorld.ArithmeticCuts.TriCut.HexCert.Packed

abbrev RawRecord := (Nat × Nat × Nat) × Nat × Nat

def nibble (u i : Nat) := Nat.mod (Nat.shiftRight u (Nat.mul 4 i)) 16

def idx (n s a b : Nat) := Nat.mod (nibble s (Nat.sub 2 (Nat.mod (Nat.add a b) 3))) n

def off (n x y z s v a i b : Nat) : Bool :=
  Nat.beq a b ||
    let w := Nat.mod (Nat.shiftRight v (Nat.mul n b)) (Nat.pow 2 n)
    let k := idx n s a b
    Nat.beq (Nat.land w (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub n k) i)) 1)) 0 &&
      (x.testBit k || y.testBit i || Nat.beq (Nat.land w z) w)

def pivot (n x y z s a i b j : Nat) : Bool :=
  let k := idx n s a b
  !(Nat.beq a b) && Nat.beq (Nat.succ (Nat.add (Nat.add k i) j)) n && (x.testBit k || y.testBit i || z.testBit j)

def walk (n x y z s u l : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | t+1, v =>
    let e := Nat.mul 4 (Nat.sub (Nat.sub l 1) t)
    let a := Nat.mod (nibble u (Nat.add e 3)) 3
    let i := Nat.mod (nibble u (Nat.add e 2)) n
    let b := Nat.mod (nibble u (Nat.add e 1)) 3
    let j := Nat.mod (nibble u e) n
    pivot n x y z s a i b j &&
      off n x y z s v a i 0 && off n x y z s v a i 1 && off n x y z s v a i 2 &&
      walk n x y z s u l t (Nat.lor v (Nat.pow 2 (Nat.add (Nat.mul n b) j)))

def check (n r : Nat) (v : RawRecord) : Bool :=
  walk n v.1.1 v.1.2.1 v.1.2.2 v.2.1 v.2.2 (r+r) (r+r) 0

end TongWorld.ArithmeticCuts.TriCut.HexCert.Packed
