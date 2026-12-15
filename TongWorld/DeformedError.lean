import TongWorld.OrbitRow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # An integer error estimate for a resolvent with a constant null vector -/

namespace TongWorld.ArithmeticCuts
open Matrix

variable {I : Type*} [Fintype I]

/-- At the largest residual coordinate, moving the residual term on the
right to the left loses at most a factor of two. -/
private theorem residual_max [Nonempty I] (v : I → I → ℤ) (Y f : I → ℤ)
    (D t a B H : ℤ) (ha : a ≠ 0) (hB : 0 ≤ B) (ht : 2*B ≤ t)
    (hv : ∀ i, ∑ j, |v i j| ≤ B) (hf : ∀ j, |f j| ≤ H)
    (he : ∀ i, t * (a * Y i) = ∑ j, v i j * (D * f j - Y j)) (i : I) :
    t * |Y i| ≤ 2*B*H*|D| := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => |Y j|) Finset.univ_nonempty
  have ht' : 0 ≤ t := by omega
  have hH : 0 ≤ H := (abs_nonneg _).trans (hf i)
  have h : t * |Y k| ≤ B * (|D| * H + |Y k|) := by
    calc
      _ ≤ |t * (a * Y k)| := by
        rw [abs_mul,abs_of_nonneg ht',abs_mul]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _)
          (Int.one_le_abs ha)) ht'
      _ = |∑ j, v k j * (D*f j - Y j)| := by rw [he]
      _ ≤ ∑ j, |v k j * (D*f j - Y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |v k j| * (|D| * H + |Y k|) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply (abs_sub _ _).trans
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)) (hk j hj)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hv k) (by positivity)
  exact (mul_le_mul_of_nonneg_left (hk i (Finset.mem_univ i)) ht').trans (by
    linarith only [h,mul_le_mul_of_nonneg_right ht (abs_nonneg (Y k))])

variable [DecidableEq I] [Zero I]

/-- The input f can range over a whole finite family. Neither the constant
nor the threshold depends on the determinant D or the selected member. -/
theorem deformed_error (A : Matrix I I ℤ) (hz : A *ᵥ (fun _ => (1:ℤ)) = 0)
    (c : ℤ) (hc : c ≠ 0)
    (horbit : ∀ g : I, ∃ v : Fin (Fintype.card I) → ℤ, ∀ j : I,
      (∑ k : Fin (Fintype.card I), v k * (A^k.val) 0 j) = if j = g then c else 0)
    (l : I → ℤ) (b : ℕ) (hb : 0 < b) (hl : ∑ j, l j = (b:ℤ))
    (f : I → I → I → ℤ) :
    ∃ K : ℤ, 0 < K ∧ ∀ (j k : I) (x : I → ℤ) (D t : ℤ), K ≤ t →
      l ⬝ᵥ x = D → x + t • (A *ᵥ x) = D • f j k →
      ∀ i, t * |(b:ℤ)*x i - D| ≤ K * |D| := by
  choose v hv using orbit_row A hz c horbit l b hl
  let B := ∑ i, ∑ r, |v i r|
  let F (j k r : I) := (b:ℤ)*f j k r - 1
  let H := ∑ j, ∑ k, ∑ r, |F j k r|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ 2*B := mul_nonneg (by decide) hB
  have h3 : 0 ≤ 2*B*H := mul_nonneg h2 hH
  have h4 := add_pos_of_pos_of_nonneg (by decide : (0:ℤ) < 1) h2
  refine ⟨1+2*B+2*B*H,add_pos_of_pos_of_nonneg h4 h3,?_⟩
  intro j k x D t ht hx hf i
  have hsum (a : I → ℤ) (ha : ∀ r, 0 ≤ a r) (r : I) : a r ≤ ∑ i, a i :=
    Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ r)
  have hmax (r) : |F j k r| ≤ H := by
    unfold H
    refine le_trans ?_ (hsum _ (fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _) j)
    refine le_trans ?_ (hsum _ (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) k)
    exact hsum _ (fun _ => abs_nonneg _) r
  let Y (r : I) := (b:ℤ)*x r-D
  refine le_trans (residual_max v Y (F j k) D t (b*c) B H (mul_ne_zero (by exact_mod_cast hb.ne') hc) hB
    ((le_add_of_nonneg_left (by decide : (0:ℤ) ≤ 1)).trans ((le_add_of_nonneg_right h3).trans ht)) (fun r => hsum _ (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) r) hmax ?_ i)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h4.le) (abs_nonneg _))
  intro r
  have he := hv r x
  rw [hx] at he
  unfold Y F
  rw [mul_assoc (b:ℤ) c,he,mul_left_comm t,dotProduct,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have h := congrFun hf s
  change x s + t * (A *ᵥ x) s = D * f j k s at h
  linear_combination (b:ℤ) * v r s * h

end TongWorld.ArithmeticCuts
