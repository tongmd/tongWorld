import TongWorld.WindowCut
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-! # Two kernels on a cyclic table -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {n p L : ℕ} [NeZero n] [Fact p.Prime]

/-- A dependence among the first L+1 rows. -/
theorem block_short {J : Type*} [Fintype J] (hl : L < n)
    (A : Matrix (ZMod n) J (ZMod p)) (ha : A.rank ≤ L) :
    ∃ x : ZMod n → ZMod p, x ≠ 0 ∧ (∀ i, L < i.val → x i = 0) ∧ x ᵥ* A = 0 := by
  let e : Fin (L+1) ↪ ZMod n := windowEmb hl
  let B := A.submatrix e id
  have hr : B.rank ≤ A.rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨e i, rfl⟩
  have hn : ¬ Function.Injective (fun v => v ᵥ* B) := by
    intro h
    have he := (Matrix.vecMul_injective_iff.mp h).rank_matrix
    rw [Fintype.card_fin] at he
    omega
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨u,v,he,hne⟩ := hn
  let w := u-v
  have hw : w ᵥ* B = 0 := by unfold w; rw [sub_vecMul,he,sub_self]
  let x := Function.extend e w 0
  have hx (i : Fin (L+1)) : x (e i) = w i := e.injective.extend_apply w 0 i
  have hz (i : ZMod n) (hi : i ∉ Set.range e) : x i = 0 :=
    Function.extend_apply' (f := e) w 0 i hi
  refine ⟨x,?_,?_,?_⟩
  · intro h
    apply hne
    apply sub_eq_zero.mp
    exact funext fun i => (hx i).symm.trans (congrFun h (e i))
  · intro i hi
    apply hz
    rintro ⟨j,rfl⟩
    have hj : (e j).val = j.val := ZMod.val_natCast_of_lt (j.isLt.trans_le hl)
    omega
  · funext j
    refine Eq.trans ?_ (congrFun hw j)
    exact (Fintype.sum_of_injective e e.injective (fun i => w i * B i j)
      (fun i => x i * A i j) (fun i hi => by simp only [hz i hi,zero_mul])
      (fun i => by simp only [hx]; rfl)).symm

variable {A B : ZMod n → ZMod n → ZMod n → ZMod p} {d : ZMod p}

/-- Independence of the two first-mode kernels uses the unit residue. -/
theorem block_disjoint (hd : d ≠ 0)
    (he : ∀ i j k, A i j k + B i j k = d*(if i+j=k then 1 else 0))
    (x : ZMod n → ZMod p)
    (ha : x ᵥ* (Matrix.of fun i (jk : ZMod n × ZMod n) => A i jk.1 jk.2) = 0)
    (hb : x ᵥ* (Matrix.of fun i (jk : ZMod n × ZMod n) => B i jk.1 jk.2) = 0) : x = 0 := by
  funext k
  have hh : ∑ i, x i * (A i 0 k + B i 0 k) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (congrFun ha (0,k)) (congrFun hb (0,k))).trans (zero_add _)
  simp [he] at hh
  exact hh.resolve_right hd

/-- A first-mode kernel of A and a second-mode kernel of B annihilate
one another under convolution. -/
theorem block_cross (hd : d ≠ 0)
    (he : ∀ i j k, A i j k + B i j k = d*(if i+j=k then 1 else 0))
    (x y : ZMod n → ZMod p)
    (ha : x ᵥ* (Matrix.of fun i (jk : ZMod n × ZMod n) => A i jk.1 jk.2) = 0)
    (hb : y ᵥ* (Matrix.of fun j (ik : ZMod n × ZMod n) => B ik.1 j ik.2) = 0)
    (k : ZMod n) :
    ∑ i, ∑ j, x i * y j * (if i+j=k then (1:ZMod p) else 0) = 0 := by
  apply mul_left_cancel₀ hd
  rw [mul_zero]
  calc
    _ = ∑ i, ∑ j, (x i * A i j k) * y j + ∑ i, ∑ j, x i * (y j * B i j k) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      linear_combination -x i * y j * he i j k
    _ = 0 := by
      have h₁ (j) : ∑ i, x i * A i j k = 0 := congrFun ha (j,k)
      have h₂ (i) : ∑ j, y j * B i j k = 0 := congrFun hb (i,k)
      rw [Finset.sum_comm (f := fun i j => (x i * A i j k) * y j)]
      simp only [← Finset.sum_mul,← Finset.mul_sum,h₁,h₂,zero_mul,mul_zero,Finset.sum_const_zero,
        zero_add]

end TongWorld.ArithmeticCuts
