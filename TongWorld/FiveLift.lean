import TongWorld.RecurrenceTensor
import TongWorld.MultiMerge

/-! # A second-order modular recurrence for the cyclic group of order five -/

namespace TongWorld.ArithmeticCuts

variable {m t : ℕ}

def fiveDen (m t : ℕ) : ℕ := (m*t)^2 + 5 - 5*m*t

private theorem five_square (hm : 2 ≤ m) (ht : 5 ≤ t) :
    10*(m*t) ≤ (m*t)^2 := by
  rw [sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hm ht)

theorem fiveDen_pos (hm : 2 ≤ m) (ht : 5 ≤ t) : 0 < fiveDen m t := by
  have h := five_square hm ht
  rw [fiveDen, mul_assoc]
  omega

theorem fiveDen_le (hm : 2 ≤ m) (ht : 5 ≤ t) : fiveDen m t ≤ (m*t)^2 := by
  have h : 10 ≤ m*t := Nat.mul_le_mul hm ht
  rw [fiveDen, mul_assoc]
  omega

private theorem fiveDen_eq (hm : 2 ≤ m) (ht : 5 ≤ t) :
    let A := (m:ℤ)*t - 2
    (fiveDen m t:ℤ) = A^2 - A - 1 := by
  have hs := five_square hm ht
  dsimp only
  rw [fiveDen,mul_assoc,Nat.cast_sub (by omega : 5*(m*t) ≤ (m*t)^2+5)]
  push_cast
  ring

private def fiveError (A : ℤ) (x : ZMod 5) : ℤ :=
  if x = 0 then -2*A else if x = 1 ∨ x = 4 then A+1 else -1

/-- The only nonzero value in the recurrence is a multiple of md. -/
private theorem five_identity (A d : ℤ) (hd : d = A^2 - A - 1) (x : ZMod 5) :
    let F := fun y => (if y = (0:ZMod 5) then d else 0) - fiveError A y
    F (x+2) + A*F (x+1) + F x = if x = 4 then d*(A+2) else 0 := by
  have hx : ∀ y : ZMod 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  rcases hx x with rfl|rfl|rfl|rfl|rfl <;> simp +decide [fiveError, hd] <;> ring

private theorem five_residue (hm : 2 ≤ m) (ht : 5 ≤ t) :
    let A := (m:ℤ)*t - 2
    let d := fiveDen m t
    ResidueCP (m*d) 2 (fun i j k : ZMod 5 =>
      (if i+j=k then (d:ℤ) else 0) - fiveError A (i+j+ -k)) := by
  intro A d
  let F := fun k : ℕ => (if (k:ZMod 5) = 0 then (d:ℤ) else 0) - fiveError A k
  let c := fun i : Fin 2 => if i = 0 then (-1:ℤ) else -A
  have hF (k : ℕ) : F (k+2) ≡ ∑ i : Fin 2, c i * F (k+i.val) [ZMOD ((m*d:ℕ):ℤ)] := by
    have h : F (k+2) + A*F (k+1) + F k = if (k:ZMod 5) = 4 then (d:ℤ)*(A+2) else 0 := by
      simpa only [F, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        five_identity A d (fiveDen_eq hm ht) k
    rw [Int.modEq_iff_dvd,Fin.sum_univ_two]
    simp only [c, if_true, Fin.val_zero, Fin.val_one, add_zero, one_ne_zero, if_false]
    refine ⟨if (k:ZMod 5) = 4 then -(t:ℤ) else 0, ?_⟩
    rw [Nat.cast_mul]
    split_ifs at h ⊢ <;> dsimp only [A] at * <;> linear_combination -h
  have hv := recurrence_cp (by norm_num : 0 < 2)
    (Nat.mul_pos (by omega : 0 < m) (fiveDen_pos hm ht)) c F hF
    (fun i : ZMod 5 => i.val) (fun j => j.val) (fun k => (-k).val)
  simpa only [F,Nat.cast_add,ZMod.natCast_zmod_val,add_neg_eq_zero] using hv

private theorem five_error_bound (hm : 2 ≤ m) (ht : 5 ≤ t) (x : ZMod 5) :
    |(fiveError ((m:ℤ)*t - 2) x:ℝ) / fiveDen m t| ≤ 2 / (t:ℝ) := by
  have hmt : (10:ℤ) ≤ (m:ℤ)*t := by exact_mod_cast (Nat.mul_le_mul hm ht)
  have hf : |fiveError ((m:ℤ)*t - 2) x| ≤ 2*((m:ℤ)*t) := by
    rw [abs_le]
    unfold fiveError
    split_ifs <;> omega
  have hs : (m*t)^2 ≤ 2 * fiveDen m t := by
    have := five_square hm ht
    rw [fiveDen,mul_assoc]
    omega
  have hd : (0:ℝ) < fiveDen m t := by exact_mod_cast fiveDen_pos hm ht
  have ht' : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [abs_div, abs_of_pos hd, div_le_div_iff₀ hd ht']
  calc
    _ ≤ 2*((m:ℝ)*t)*t := mul_le_mul_of_nonneg_right (by exact_mod_cast hf) ht'.le
    _ = (m:ℝ)*t*(2*t) := by ring
    _ ≤ ((m:ℝ)*t)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_right t hm)
        (by positivity)
    _ ≤ _ := by exact_mod_cast hs

/-- On the five-element group two products suffice at quadratic
denominator growth. The denominator applies to the sum of the products. -/
theorem five_lift (hm : 2 ≤ m) (ht : 5 ≤ t) :
    MultiFeasible (fun i j : ZMod 5 => i+j) m 2 (fiveDen m t) (8/(t:ℝ)) := by
  let d := fiveDen m t
  let A := (m:ℤ)*t - 2
  let E := fun i j k : ZMod 5 => (fiveError A (i+j+ -k):ℝ)/d
  have hd : 0 < d := fiveDen_pos hm ht
  obtain ⟨a,b,c,U,hu,hU⟩ := five_residue hm ht
  choose G hG using fun i j k => (hU i j k).dvd
  let c' := fun l k => c l k / (d:ℝ)
  have hs (i j k : ZMod 5) :
      ∑ l, a l i*b l j*c' l k = (U i j k:ℝ)/d := by
    simp only [c', ← mul_div_assoc, ← Finset.sum_div, hu]
  refine ⟨hd,a,b,c',U,G,E,hs,?_,?_⟩
  · intro i j k
    have hg := congrArg (Int.cast : ℤ → ℝ) (hG i j k)
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Int.cast_ite,
      Int.cast_zero] at hg
    rw [hs]
    unfold E
    have hd' : (d:ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hd'
    rw [add_mul,add_mul,div_mul_cancel₀ _ hd',div_mul_cancel₀ _ hd',
      ite_mul, one_mul, zero_mul]
    dsimp only [d,A] at *
    linear_combination -hg
  · have he (i j k : ZMod 5) : E i j k ^ 2 ≤ (2/(t:ℝ))^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (five_error_bound hm ht _) _
    apply le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => he i j k)
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_ofNat,div_eq_mul_inv]
    linarith only [sq_nonneg ((t:ℝ)⁻¹)]

end TongWorld.ArithmeticCuts
