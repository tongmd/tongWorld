import TongWorld.RecurrenceTensor
import TongWorld.MultiMerge

/-! # Short recurrences with a bounded error on the cyclic addition table -/

namespace TongWorld.ArithmeticCuts

def cycleSpike (n k : ℕ) : ℤ := if (k : ZMod n) = 0 then 1 else 0

variable {m R d n : ℕ} [NeZero n]

/-- The error only needs to be controlled at arguments from zero to 3(n−1).
The recurrence holds at all indices, with no periodicity requirement on f. -/
theorem cycle_sequence (hm : 2 ≤ m) (hd : 0 < d) (hR : 0 < R)
    (f : ℕ → ℤ) (c : Fin R → ℤ)
    (hf : let F := fun k => (d:ℤ)*cycleSpike n k - f k
          ∀ k, F (k+R) ≡ ∑ i, c i * F (k+i.val) [ZMOD ((m*d:ℕ):ℤ)])
    {ε : ℝ} (he : ∀ k, k ≤ 3*(n-1) → (n:ℝ)*|(f k:ℝ)| ≤ (d:ℝ)*ε) :
    MultiFeasible (fun i j : ZMod n => i+j) m R d ε := by
  let t (i j k : ZMod n) := i.val+j.val+(-k).val
  let E (i j k : ZMod n) := (f (t i j k):ℝ)/d
  have h (i j k : ZMod n) : cycleSpike n (t i j k) = if i+j=k then 1 else 0 := by
    simp only [cycleSpike,t,Nat.cast_add,ZMod.natCast_zmod_val,add_neg_eq_zero]
  obtain ⟨a,b,c',U,hu,hU⟩ := recurrence_cp hR (Nat.mul_pos (by omega : 0 < m) hd)
    c (fun k => (d:ℤ)*cycleSpike n k - f k) hf (fun i : ZMod n => i.val) (fun i => i.val) (fun k => (-k).val)
  choose G hG using fun i j k => (hU i j k).dvd
  have hs (i j k : ZMod n) : ∑ l, a l i*b l j*(c' l k/(d:ℝ)) = (U i j k:ℝ)/d := by
    simp only [← mul_div_assoc, ← Finset.sum_div, hu]
  have hd' : (0:ℝ) < d := by positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have hn' : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hn
  refine ⟨hd,a,b,fun l k => c' l k / d,U,G,E,hs,?_,?_⟩
  · intro i j k
    have hg := congrArg (Int.cast : ℤ → ℝ) (hG i j k)
    change (↑((d:ℤ)*cycleSpike n (t i j k) - f (t i j k) - U i j k) : ℝ) = _ at hg
    rw [h] at hg
    push_cast at hg
    rw [hs]
    unfold E
    apply mul_right_cancel₀ hd'.ne'
    rw [add_mul,add_mul,div_mul_cancel₀ _ hd'.ne',div_mul_cancel₀ _ hd'.ne']
    split_ifs at hg ⊢ <;> linear_combination -hg
  · have hb (i j k : ZMod n) : E i j k ^ 2 ≤ (ε/n)^2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      unfold E
      rw [abs_div,abs_of_pos hd',div_le_div_iff₀ hd' hn',
        mul_comm,mul_comm ε]
      exact he _ (by unfold t; have := i.val_lt; have := j.val_lt; have := (-k).val_lt; omega)
    apply le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => hb i j k)
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    calc
      _ = ε^2 * (n:ℝ) := by
        rw [← mul_assoc (n:ℝ) (n:ℝ) ((ε/n)^2),← sq,← mul_pow,mul_div_cancel₀ _ hn'.ne',
          mul_comm]
      _ ≤ ε^2 * (n:ℝ)^2 := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 2)) (sq_nonneg _)

/-- Coefficients of the error numerator may depend arbitrarily on the
index. Polynomial dependence on the scale gives a uniform tolerance bound. -/
theorem cycle_growth (hm : 2 ≤ m) (hR : 0 < R) (q j : ℕ)
    (s : Fin (j+1) → ℕ → ℤ) (C : ℕ)
    (h : ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, t^(q+j) ≤ d ∧ d ≤ C*t^(q+j) ∧ ∃ c : Fin R → ℤ,
      let F := fun k => (d:ℤ)*cycleSpike n k - ∑ a : Fin (j+1), (t:ℤ)^a.val * s a k
      ∀ k, F (k+R) ≡ ∑ i, c i * F (k+i.val) [ZMOD ((m*d:ℕ):ℤ)]) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^(q+j) ∧
      MultiFeasible (fun i j : ZMod n => i+j) m R d (B/(t:ℝ)^q) := by
  let v (k : ℕ) := ∑ a, |(s a k:ℝ)|
  let B := 1+(n:ℝ)*∑ k ∈ Finset.range (3*(n-1)+1), v k
  have hv (k) : 0 ≤ v k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 1 ≤ B := by unfold B; exact le_add_of_nonneg_right (by positivity)
  refine ⟨B,hB,fun t ht => ?_⟩
  obtain ⟨d,hd,hu,c,hc⟩ := h t ht
  refine ⟨d,hu,cycle_sequence hm (lt_of_lt_of_le (by positivity) hd) hR
    (fun k => ∑ a : Fin (j+1), (t:ℤ)^a.val * s a k) c hc ?_⟩
  intro k hk
  have hb : (n:ℝ)*v k ≤ B := by
    have hh := Finset.single_le_sum (f := v) (fun i _ => hv i)
      (show k ∈ Finset.range (3*(n-1)+1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans
      (le_add_of_nonneg_left zero_le_one)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hle : |(↑(∑ a : Fin (j+1), (t:ℤ)^a.val * s a k):ℝ)| ≤ (t:ℝ)^j * v k := by
    push_cast
    unfold v
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^a.val)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht' (Nat.le_of_lt_succ a.isLt))
      (abs_nonneg _)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (n:ℝ)*((t:ℝ)^j*v k)*t^q := by gcongr
    _ = (t:ℝ)^(q+j)*((n:ℝ)*v k) := by rw [pow_add]; ring
    _ ≤ (d:ℝ)*B := mul_le_mul (by exact_mod_cast hd) hb (by positivity) (by positivity)

end TongWorld.ArithmeticCuts
