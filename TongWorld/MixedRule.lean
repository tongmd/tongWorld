import TongWorld.TriPattern

/-! # A skew matrix using one contraction in each of the three modes -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {n r : ℕ} {K : Type*}

def mixedCoord (s : Fin 3 → Fin n) (x y : Slot n) (a : Fin 3) : Fin n :=
  if x.1 = a then x.2 else if y.1 = a then y.2 else s a

def mixedCut [Zero K] [Neg K] (s : Fin 3 → Fin n) (T : Table n K) (x y : Slot n) : K :=
  let z := T (mixedCoord s x y 0) (mixedCoord s x y 1) (mixedCoord s x y 2)
  if x.1 = y.1 then 0 else if x.1 < y.1 then z else -z

def mixedTest [Zero K] [Neg K] (s : Fin 3 → Fin n) (T : Table n K) (u v : Arm n r) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K :=
  Matrix.of fun i j => mixedCut s T
    (Sum.elim (fun a => (u a).1) (fun a => (v a).2) i)
    (Sum.elim (fun b => (u b).2) (fun b => (v b).1) j)

def mixedWeight (s : Fin 3 → Fin n) (x y : Slot n) : ℕ :=
  (mixedCoord s x y 0).val + (mixedCoord s x y 1).val + (mixedCoord s x y 2).val

def MixedFits (m : ℕ × ℕ × ℕ) (s : Fin 3 → Fin n) (x y : Slot n) : Prop :=
  m.1.testBit (mixedCoord s x y 0).val = true ∨
    m.2.1.testBit (mixedCoord s x y 1).val = true ∨
    m.2.2.testBit (mixedCoord s x y 2).val = true

def MixedChain {l : ℕ} (m : ℕ × ℕ × ℕ) (s : Fin 3 → Fin n) (t : Arm n l) : Prop :=
  (∀ i, (t i).1.1 ≠ (t i).2.1 ∧ MixedFits m s (t i).1 (t i).2 ∧
    mixedWeight s (t i).1 (t i).2 + 1 = n) ∧
  ∀ i j, i < j → (t i).1.1 = (t j).2.1 ∨
    (MixedFits m s (t i).1 (t j).2 ∧ n ≤ mixedWeight s (t i).1 (t j).2)

def MixedCert (n r : ℕ) (m : ℕ × ℕ × ℕ) : Prop :=
  ∃ (s : Fin 3 → Fin n) (t : Arm n (r+r)), MixedChain m s t

def MixedDetected [Field K] (r : ℕ) (T : Table n K) : Prop :=
  ∃ (X Y Z : Fin n → Fin n → K) (s : Fin 3 → Fin n) (u v : Arm n r),
    (mixedTest s (fun i j k => eval3 T (X i) (Y j) (Z k)) u v).det ≠ 0

end TongWorld.ArithmeticCuts.TriCut
