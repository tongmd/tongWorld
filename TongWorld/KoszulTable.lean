import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fin.Rev
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A square submatrix of the three-slice Koszul flattening -/

namespace TongWorld.ArithmeticCuts
open Matrix
variable {l : ℕ} {K : Type*}

abbrev KoszulIndex (l : ℕ) := Fin (l+1) ⊕ (Fin (l+1) ⊕ Bool)

def koszulEnd (l : ℕ) (b : Bool) : Fin (l+1) := if b then Fin.last l else 0

def koszulMinor [Neg K] [Zero K] (W P Q : Matrix (Fin (l+1)) (Fin (l+1)) K) :
    Matrix (KoszulIndex l) (KoszulIndex l) K :=
  let e := koszulEnd l
  fromBlocks 0 (Matrix.of fun i => Sum.elim (fun j => P i j) (fun b => -Q i (e b)))
    (Matrix.of (Sum.elim (fun i j => -P i j) (fun b j => Q (e b) j)))
    (fromBlocks 0 (W.submatrix id e) (-(W.submatrix e id)) 0)

def koszulSlice (A : Fin (l+2) → Fin (l+2) → Fin (l+2) → K) (i : Fin (l+2)) :
    Matrix (Fin (l+1)) (Fin (l+1)) K :=
  Matrix.of fun j k => A i j.castSucc k.rev.castSucc

def koszulTable [Neg K] [Zero K] (A : Fin (l+2) → Fin (l+2) → Fin (l+2) → K) :
    Matrix (KoszulIndex l) (KoszulIndex l) K :=
  koszulMinor (koszulSlice A 0) (koszulSlice A 1) (koszulSlice A 2)

end TongWorld.ArithmeticCuts
