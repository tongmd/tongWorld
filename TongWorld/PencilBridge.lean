import TongWorld.PencilProduct
import TongWorld.TriVolume

/-! # From the rank of a three-slice matrix to a Koszul minor -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut

variable {n : ℕ} {K : Type*} [Field K]

/-- Contract the first mode against a vector. -/
def slice (B : Table n K) (f : V n K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j k => ∑ i, f i * B i j k

/-- A three-slice Koszul matrix with upper blocks `P`, `Q`, `W` in that order. -/
def block (P Q W : Matrix (Fin n) (Fin n) K) : Matrix (Slot n) (Slot n) K :=
  Matrix.of fun x y =>
    let a := ![W, P, Q] (x.1 + y.1) x.2 y.2
    if x.1 = y.1 then 0 else if x.1 < y.1 then a else -a

/-- One length-`n` component of a vector in the three-slot space. -/
def part (x : Slot n → K) (a : Fin 3) : V n K := fun i => x (a, i)

section
variable (P Q W : Matrix (Fin n) (Fin n) K) (x : Slot n → K)

theorem block_mulVec_zero :
    part (block P Q W *ᵥ x) 0 = P *ᵥ part x 1 + Q *ᵥ part x 2 := by
  funext i
  simp +decide only [part, block, of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, mul_neg, Finset.sum_neg_distrib, if_true, if_false, sub_eq_add_neg]
  rfl

theorem block_mulVec_one :
    part (block P Q W *ᵥ x) 1 = -(P *ᵥ part x 0) + W *ᵥ part x 2 := by
  funext i
  simp +decide only [part, block, of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, mul_neg, Finset.sum_neg_distrib, if_true, if_false, sub_eq_add_neg]
  rfl

theorem block_mulVec_two :
    part (block P Q W *ᵥ x) 2 = -(Q *ᵥ part x 0) - W *ᵥ part x 1 := by
  funext i
  simp +decide only [part, block, of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, mul_neg, Finset.sum_neg_distrib, if_true, if_false, sub_eq_add_neg]
  rfl

theorem vecMul_block_zero :
    part (x ᵥ* block P Q W) 0 = -(part x 1 ᵥ* P) - part x 2 ᵥ* Q := by
  funext i
  simp +decide only [part, block, of_apply, vecMul, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, mul_neg, Finset.sum_neg_distrib, if_true, if_false, sub_eq_add_neg]
  rfl

theorem vecMul_block_one :
    part (x ᵥ* block P Q W) 1 = part x 0 ᵥ* P - part x 2 ᵥ* W := by
  funext i
  simp +decide only [part, block, of_apply, vecMul, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, mul_neg, Finset.sum_neg_distrib, if_true, if_false, sub_eq_add_neg]
  rfl

theorem vecMul_block_two :
    part (x ᵥ* block P Q W) 2 = part x 0 ᵥ* Q + part x 1 ᵥ* W := by
  funext i
  simp +decide only [part, block, of_apply, vecMul, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_three, Pi.add_apply, Pi.neg_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, mul_neg, Finset.sum_neg_distrib, if_true, if_false, sub_eq_add_neg]
  rfl

end

theorem eval3_slice (B : Table n K) (f : V n K) (j k : Fin n) :
    eval3 B f (Pi.single j 1) (Pi.single k 1) = slice B f j k := by
  simp [eval3, slice, Pi.single_apply, mul_ite, ite_mul]

variable [NeZero n]

/-- A full `2n`-minor of the three-slice matrix gives the required test.
The two arms encode the first and second halves of the selected rows and columns. -/
theorem bridge (B : Table n K) (f g : V n K) (hn : 3 ≤ n)
    (h : 2*n ≤ (block (slice B f) (slice B g) (slice B (Pi.single 0 1))).rank) :
    Detected n B := by
  let M := block (slice B f) (slice B g) (slice B (Pi.single 0 1))
  rw [two_mul] at h
  obtain ⟨r, c, hdet⟩ := flat_minor_of_le M h
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let u : Arm n n := fun a => (r (e (.inl a)), c (e (.inl a)))
  let v : Arm n n := fun a => (c (e (.inr a)), r (e (.inr a)))
  let s : Fin 3 → Fin n := Fin.castLE hn
  let X : Fin n → V n K := Function.extend s ![Pi.single 0 1, f, g] 0
  let Y : Fin n → V n K := fun j => Pi.single j 1
  let T : Table n K := fun i j k => eval3 B (X i) (Y j) (Y k)
  have ht (a : Fin 3) (j k : Fin n) :
      T (s a) j k = ![slice B (Pi.single 0 1), slice B f, slice B g] a j k := by
    unfold T Y X
    rw [(Fin.castLE_injective hn).extend_apply, eval3_slice]
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> rfl
  have hcut (x y : Slot n) : cut s T x y = M x y := by
    simp only [cut, pick, ht, M, block, of_apply]
  have he : test s T u v = (M.submatrix r c).submatrix e e := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> exact hcut _ _
  refine ⟨X, Y, Y, s, u, v, ?_⟩
  change (test s T u v).det ≠ 0
  rw [he, det_submatrix_equiv_self]
  exact hdet

end TongWorld.ArithmeticCuts.Pencil
