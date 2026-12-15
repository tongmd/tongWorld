import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Triangular certificates for three-slice Koszul minors -/

namespace TongWorld.ArithmeticCuts
open Matrix
namespace TriCut

variable {K : Type*} {n m : ℕ}

abbrev Slot (n : ℕ) := Fin 3 × Fin n
abbrev Table (n : ℕ) (K : Type*) := Fin n → Fin n → Fin n → K
abbrev Arm (n m : ℕ) := Fin m → Slot n × Slot n

/-- Slice 0 for the blocks 12, slice 1 for 01, slice 2 for 02. -/
def pick (s : Fin 3 → Fin n) (i j : Fin 3) : Fin n :=
  s (i+j)

def cut [Zero K] [Neg K] (s : Fin 3 → Fin n) (T : Table n K) (x y : Slot n) : K :=
  let a := T (pick s x.1 y.1) x.2 y.2
  if x.1 = y.1 then 0 else if x.1 < y.1 then a else -a

def panel [Zero K] [Neg K] (s : Fin 3 → Fin n) (T : Table n K)
    (u v : Fin m → Slot n) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => cut s T (u i) (v j)

def test [Zero K] [Neg K] (s : Fin 3 → Fin n) (T : Table n K)
    (u v : Arm n m) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.of fun i j => cut s T
    (Sum.elim (fun a => (u a).1) (fun a => (v a).2) i)
    (Sum.elim (fun b => (u b).2) (fun b => (v b).1) j)

def weight (s : Fin 3 → Fin n) (x y : Slot n) : ℕ :=
  (pick s x.1 y.1).val + x.2.val + y.2.val

def sees (s : Fin 3 → Fin n) (X Y : Fin n → Prop) (x y : Slot n) : Prop :=
  X (pick s x.1 y.1) ∨ Y x.2

/-- Each half supplies one triangular diagonal block. The weights on
the diagonal must be n−1. Above it are zeros or weights at least n. -/
def Fits (s : Fin 3 → Fin n) (X Y : Fin n → Prop) (u : Arm n m) : Prop :=
  (∀ i, (u i).1.1 ≠ (u i).2.1 ∧ sees s X Y (u i).1 (u i).2 ∧
    weight s (u i).1 (u i).2 + 1 = n) ∧
  ∀ i j, i < j → (u i).1.1 = (u j).2.1 ∨
    (sees s X Y (u i).1 (u j).2 ∧ n ≤ weight s (u i).1 (u j).2)

def Apart (s : Fin 3 → Fin n) (X Y : Fin n → Prop) (u v : Arm n m) : Prop :=
  ∀ i j, (u i).1.1 = (v j).1.1 ∨
    (sees s X Y (u i).1 (v j).1 ∧ n ≤ weight s (u i).1 (v j).1)

def Visible [Zero K] (T : Table n K) (X Y Z : Fin n → Prop) : Prop :=
  ∀ i j k, X i ∨ Y j ∨ Z k →
    (i.val+j.val+k.val+1=n → T i j k ≠ 0) ∧ (n ≤ i.val+j.val+k.val → T i j k = 0)

variable [Field K] {s : Fin 3 → Fin n} {T : Table n K} {X Y Z : Fin n → Prop}

private theorem cut_zero (h : Visible T X Y Z) (x y : Slot n)
    (he : x.1 = y.1 ∨ (sees s X Y x y ∧ n ≤ weight s x y)) : cut s T x y = 0 := by
  rcases he with he|⟨ha,hw⟩
  · simp [cut,he]
  have hz := (h _ _ y.2 (ha.imp_right Or.inl)).2 hw
  simp [cut,hz]

private theorem cut_flip (x y : Slot n) :
    cut s T x y = -cut s (fun i j k => T i k j) y x := by
  simp only [cut,pick,add_comm y.1 x.1]
  split_ifs <;> first | rfl | simp | omega
  all_goals omega

private theorem panel_unit (h : Visible T X Y Z) {u : Arm n m} (hu : Fits s X Y u) :
    (panel s T (fun i => (u i).1) (fun j => (u j).2)).det ≠ 0 := by
  let M := panel s T (fun i => (u i).1) (fun j => (u j).2)
  have htri : M.BlockTriangular OrderDual.toDual := fun i j hlt =>
    cut_zero h _ _ (hu.2 i j hlt)
  change M.det ≠ 0
  rw [det_of_lowerTriangular M htri]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  obtain ⟨he,ha,hw⟩ := hu.1 i
  have hn := (h _ _ (u i).2.2 (ha.imp_right Or.inl)).1 hw
  simp only [M,panel,of_apply,cut,if_neg he]
  split <;> simp [hn]

/-- Two ordered lists certify a nonsingular minor of order 2m.
All unconstrained entries of the three slices can vary independently. -/
theorem test_unit (h : Visible T X Y Z) {u v : Arm n m}
    (hu : Fits s X Y u) (hv : Fits s X Z v) (ha : Apart s X Y u v) :
    (test s T u v).det ≠ 0 := by
  let S := fun i j k => T i k j
  have ht : Visible S X Z Y := by
    intro i j k hk
    simpa only [S,Nat.add_right_comm i.val j.val k.val] using
      h i k j (hk.imp_right Or.symm)
  let A := panel s T (fun i => (u i).1) (fun i => (u i).2)
  let B := panel s T (fun i => (v i).2) (fun i => (u i).2)
  let C := panel s S (fun i => (v i).1) (fun i => (v i).2)
  have he : test s T u v = fromBlocks A 0 B (-Cᵀ) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · exact cut_zero h _ _ (ha i j)
    · rfl
    · exact cut_flip _ _
  rw [he,det_fromBlocks_zero₁₂,det_neg,det_transpose]
  exact mul_ne_zero (panel_unit h hu) (mul_ne_zero (by simp) (panel_unit ht hv))

end TriCut
end TongWorld.ArithmeticCuts
