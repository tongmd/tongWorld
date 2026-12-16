import TongWorld.DuoBits

/-! # Checking pivot choices in decreasing order of priority

A target tree stores either a disjoint matching or a branching proof
on the missing source displacements. At the last step a change of
source is permitted only if its priority is strictly larger.
-/

namespace TongWorld.ArithmeticCuts.Pencil.Duo

structure Ladder where
  period : ℕ
  high : ℕ
  middle : List ℕ
  later : List ℕ
  last : List ℕ

def level (p : Ladder) (x : ℕ) : ℕ :=
  if x.testBit 0 then
    if p.high.testBit (x % p.period) then 3 else if p.middle.contains x then 2 else 1
  else if p.later.contains x || p.last.contains x then 2 else 0

def finishLevel (p : Ladder) (m y k z : ℕ) : Bool :=
  if k = 0 then level p ((2^m-1) ^^^ z) < level p y
  else k == 1 && (List.range m).all fun a =>
    a == 0 || z.testBit a || level p ((2^m-1) ^^^ (z ||| 2^a)) < level p y

/-- If a usable pair fails, at least one endpoint is absent. -/
def excludeTree (p : Ladder) (m u y : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, z, w =>
    if w % 32 = 31 then finishLevel p m y k z
    else if w % 32 = 0 then
      let a := w >>> 5 % 32
      let b := w >>> 10 % 32
      let l := w >>> 25 % 1048576
      0 < a && a < b && b < m && !z.testBit a && !z.testBit b &&
        paired m u y a b (w >>> 15 % 32) (w >>> 20 % 32) &&
        excludeTree p m u y k (z ||| 2^a) ((w >>> 45) % 2^l) &&
        excludeTree p m u y k (z ||| 2^b) (w >>> (45+l))
    else
      let a := w % 32
      a < m && !z.testBit a && alone m u y a false &&
        excludeTree p m u y k (z ||| 2^a) (w >>> 5)

abbrev Leaf := Bool → ℕ → ℕ → Bool

def baseCheck (p : Ladder) (m u q : ℕ) : Leaf :=
  fun full y w =>
    if w % 2 = 0 then matching m u y false (q+1) 0 (w >>> 1)
    else full && excludeTree p m u y (q+1) 0 (w >>> 1)

def descend (f : Leaf) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, y, w => f true y (w >>> 1)
  | i+1, h, y, w =>
    if h = 0 then f true (y ||| (2^(i+1)-1)) (w >>> 1)
    else if w % 2 = 1 then f false y (w >>> 1)
    else
      let l := w >>> 1 % 1048576
      descend f i h (y ||| 2^i) ((w >>> 21) % 2^l) &&
        descend f i (h-1) y (w >>> (21+l))

/-- Split the top levels into separate proof terms of bounded size. -/
inductive Checked (f : Leaf) : ℕ → ℕ → ℕ → Prop
  | word {i h y : ℕ} (w : ℕ) (hw : descend f i h y w = true) : Checked f i h y
  | fork {i h y : ℕ} (hh : h ≠ 0)
      (left : Checked f i h (y ||| 2^i)) (right : Checked f i (h-1) y) :
      Checked f (i+1) h y

end TongWorld.ArithmeticCuts.Pencil.Duo
