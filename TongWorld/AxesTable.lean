import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A square Koszul minor with two adjustable endpoint blocks -/

namespace TongWorld.ArithmeticCuts
open Matrix
variable {l t : ℕ} {K : Type*}

abbrev AxesIndex (l t : ℕ) := Fin l ⊕ (Fin l ⊕ (Fin t ⊕ Fin t))

/-- A common target for the three changes of coordinates. Only the
first mode uses the three slice labels. -/
abbrev AxesModes (l t : ℕ) := Fin 3 ⊕ (Fin l ⊕ (Fin t ⊕ Fin t))

def axesBlock : AxesIndex l t → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

def axesSlot : AxesIndex l t → AxesModes l t :=
  Sum.elim (fun i => .inr (.inl i)) Sum.inr

def axesMinor [Neg K] [Zero K] (P : Matrix (Fin l) (Fin l) K)
    (Q W : Matrix (Fin l) (Fin t ⊕ Fin t) K) (Q' W' : Matrix (Fin t ⊕ Fin t) (Fin l) K) :
    Matrix (AxesIndex l t) (AxesIndex l t) K :=
  fromBlocks 0 (Matrix.of fun i => Sum.elim (fun j => P i j) (fun b => -Q i b))
    (Matrix.of (Sum.elim (fun i j => -P i j) (fun b j => Q' b j)))
    (fromBlocks 0 W (-W') 0)

/-- The first three coordinates give slices W,P,Q.
The last two coordinate groups are for the low and high vectors. -/
def axesTable [Neg K] [Zero K] (A : AxesModes l t → AxesModes l t → AxesModes l t → K) :
    Matrix (AxesIndex l t) (AxesIndex l t) K :=
  axesMinor (Matrix.of fun i j => A (.inl 1) (.inr (.inl i)) (.inr (.inl j)))
    (Matrix.of fun i b => A (.inl 2) (.inr (.inl i)) (.inr (.inr b)))
    (Matrix.of fun i b => A (.inl 0) (.inr (.inl i)) (.inr (.inr b)))
    (Matrix.of fun b j => A (.inl 2) (.inr (.inr b)) (.inr (.inl j)))
    (Matrix.of fun b j => A (.inl 0) (.inr (.inr b)) (.inr (.inl j)))

/-- The same multilinear expression as the integer mode change. -/
def axesChange {I J : Type*} [Fintype I] [CommRing K] (A : I → I → I → K)
    (X Y Z : J → I → K) (x y z : J) : K :=
  ∑ i, ∑ j, ∑ k, X x i * Y y j * Z z k * A i j k

end TongWorld.ArithmeticCuts
