import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Two disjoint kernels with common vanishing binomial moments -/

namespace TongWorld.ArithmeticCuts
open Matrix Module

section
variable {p n : ℕ} [Fact p.Prime] [NeZero n]

private theorem block_rank_null {J : Type*} [Fintype J] (A : Matrix (ZMod n) J (ZMod p)) :
    A.rank + finrank (ZMod p) (LinearMap.ker A.vecMulLinear) = n := by
  have h := A.vecMulLinear.finrank_range_add_finrank_ker
  rwa [range_vecMulLinear,← A.rank_eq_finrank_span_row,finrank_pi,ZMod.card] at h

/-- The first t rows form a unit lower triangular matrix, even in
characteristics dividing some of the factorials. -/
private theorem block_moment_rank {t : ℕ} (ht : t ≤ n) :
    t ≤ (Matrix.of fun (i : ZMod n) (a : Fin t) => (i.val.choose a.val : ZMod p)).rank := by
  let W := Matrix.of fun (i : ZMod n) (a : Fin t) => (i.val.choose a.val : ZMod p)
  let e (a : Fin t) := (a.val : ZMod n)
  let V := W.submatrix e id
  have hv (i j : Fin t) : V i j = (i.val.choose j.val : ZMod p) := by
    simp only [V,W,e,submatrix_apply,of_apply,id_eq,ZMod.val_natCast_of_lt (i.isLt.trans_le ht)]
  have htri : V.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i.val < j.val at hij
    rw [hv,Nat.choose_eq_zero_of_lt hij,Nat.cast_zero]
  have hdet : V.det = 1 := by
    rw [det_of_lowerTriangular V htri]
    simp [hv]
  have hfull : V.rank = t := by
    rw [rank_of_isUnit V ((isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)),
      Fintype.card_fin]
  refine hfull.ge.trans ?_
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨e i,rfl⟩

end

/-- Both kernels lie in a common subspace of codimension t. Since
their intersection is zero, the sum of their nullities is at most n−t. -/
theorem block_nullity {p n R L t : ℕ} [Fact p.Prime] [NeZero n] (ht : t ≤ n)
    (A B : Matrix (ZMod n) (ZMod n × ZMod n) (ZMod p))
    (ha : A.rank ≤ R) (hb : B.rank ≤ L)
    (hd : ∀ x : ZMod n → ZMod p, x ᵥ* A = 0 → x ᵥ* B = 0 → x = 0)
    (hA : ∀ x : ZMod n → ZMod p, x ᵥ* A = 0 → ∀ a : Fin t,
      ∑ i : ZMod n, x i * (i.val.choose a.val : ZMod p) = 0)
    (hB : ∀ x : ZMod n → ZMod p, x ᵥ* B = 0 → ∀ a : Fin t,
      ∑ i : ZMod n, x i * (i.val.choose a.val : ZMod p) = 0) :
    n+t ≤ R+L := by
  let W := Matrix.of fun (i : ZMod n) (a : Fin t) => (i.val.choose a.val : ZMod p)
  have hi : LinearMap.ker A.vecMulLinear ⊓ LinearMap.ker B.vecMulLinear = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx => hd x hx.1 hx.2
  have hs : LinearMap.ker A.vecMulLinear ⊔ LinearMap.ker B.vecMulLinear ≤
      LinearMap.ker W.vecMulLinear :=
    sup_le (fun x hx => funext (hA x hx)) (fun x hx => funext (hB x hx))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker A.vecMulLinear) (LinearMap.ker B.vecMulLinear)
  rw [hi,finrank_bot,add_zero] at hdim
  have hsum := Submodule.finrank_mono hs
  rw [hdim] at hsum
  have hr : t ≤ W.rank := block_moment_rank ht
  have h₁ := block_rank_null A
  have h₂ := block_rank_null B
  have h₃ := block_rank_null W
  omega

end TongWorld.ArithmeticCuts
