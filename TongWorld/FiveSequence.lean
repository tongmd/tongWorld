import TongWorld.RecurrenceTensor
import TongWorld.MultiMerge

/-! # Short recurrences with a bounded error on the five-label table -/

namespace TongWorld.ArithmeticCuts

variable {m R d : ℕ}

def fiveSpike (k : ℕ) : ℤ := if (k : ZMod 5) = 0 then 1 else 0

/-- The error only needs to be controlled at arguments from zero to twelve.
The recurrence holds at all indices, with no periodicity requirement on f. -/
theorem five_sequence (hm : 2 ≤ m) (hd : 0 < d) (hR : 0 < R)
    (f : ℕ → ℤ) (c : Fin R → ℤ)
    (hf : let F := fun k => (d:ℤ)*fiveSpike k - f k
          ∀ k, F (k+R) ≡ ∑ i, c i * F (k+i.val) [ZMOD ((m*d:ℕ):ℤ)])
    {ε : ℝ} (he : ∀ k, k ≤ 12 → 3*|(f k:ℝ)| ≤ (d:ℝ)*ε) :
    MultiFeasible (fun i j : ZMod 5 => i+j) m R d ε := by
  let t (i j k : ZMod 5) := i.val+j.val+(-k).val
  let E (i j k : ZMod 5) := (f (t i j k):ℝ)/d
  have h (i j k : ZMod 5) : fiveSpike (t i j k) = if i+j=k then 1 else 0 := by
    simp only [fiveSpike,t,Nat.cast_add,ZMod.natCast_zmod_val,add_neg_eq_zero]
  obtain ⟨a,b,c',U,hu,hU⟩ := recurrence_cp hR (Nat.mul_pos (by omega : 0 < m) hd)
    c (fun k => (d:ℤ)*fiveSpike k - f k) hf (fun i : ZMod 5 => i.val) (fun i => i.val) (fun k => (-k).val)
  choose G hG using fun i j k => (hU i j k).dvd
  have hs (i j k : ZMod 5) : ∑ l, a l i*b l j*(c' l k/(d:ℝ)) = (U i j k:ℝ)/d := by
    simp only [← mul_div_assoc, ← Finset.sum_div, hu]
  have hd' : (0:ℝ) < d := by positivity
  refine ⟨hd,a,b,fun l k => c' l k / d,U,G,E,hs,?_,?_⟩
  · intro i j k
    have hg := congrArg (Int.cast : ℤ → ℝ) (hG i j k)
    change (↑((d:ℤ)*fiveSpike (t i j k) - f (t i j k) - U i j k) : ℝ) = _ at hg
    rw [h] at hg
    push_cast at hg
    rw [hs]
    unfold E
    apply mul_right_cancel₀ hd'.ne'
    rw [add_mul,add_mul,div_mul_cancel₀ _ hd'.ne',div_mul_cancel₀ _ hd'.ne']
    split_ifs at hg ⊢ <;> linear_combination -hg
  · have hb (i j k : ZMod 5) : E i j k ^ 2 ≤ (ε/3)^2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      unfold E
      rw [abs_div,abs_of_pos hd',div_le_div_iff₀ hd' (by norm_num : (0:ℝ) < 3),
        mul_comm,mul_comm ε]
      exact he _ (by unfold t; have := i.val_lt; have := j.val_lt; have := (-k).val_lt; omega)
    apply le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => hb i j k)
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,Nat.cast_ofNat]
    nlinarith only [sq_nonneg ε]

/-- An affine error numerator and a polynomial-size grid provide uniform
constants at all integer scales. -/
theorem five_growth (hm : 2 ≤ m) (hR : 0 < R) (q j : ℕ) (s w : ℕ → ℤ)
    (C : ℕ)
    (h : ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, t^(q+j) ≤ d ∧ d ≤ C*t^(q+j) ∧ ∃ c : Fin R → ℤ,
      let F := fun k => (d:ℤ)*fiveSpike k - ((t:ℤ)^j * s k + w k)
      ∀ k, F (k+R) ≡ ∑ i, c i * F (k+i.val) [ZMOD ((m*d:ℕ):ℤ)]) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^(q+j) ∧
      MultiFeasible (fun i j : ZMod 5 => i+j) m R d (B/(t:ℝ)^q) := by
  let v (k : ℕ) := |(s k:ℝ)| + |(w k:ℝ)|
  let B := 1+3*∑ k ∈ Finset.range 13, v k
  have hv (k) : 0 ≤ v k := by unfold v; positivity
  have hB : 1 ≤ B := by unfold B; exact le_add_of_nonneg_right (by positivity)
  refine ⟨B,hB,fun t ht => ?_⟩
  obtain ⟨d,hd,hu,c,hc⟩ := h t ht
  refine ⟨d,hu,five_sequence hm (lt_of_lt_of_le (by positivity) hd) hR
    (fun k => (t:ℤ)^j * s k + w k) c hc ?_⟩
  intro k hk
  have hb : 3*v k ≤ B := by
    have hh := Finset.single_le_sum (f := v) (fun i _ => hv i)
      (show k ∈ Finset.range 13 by simp; omega)
    unfold B
    linarith only [hh]
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hle : |(↑((t:ℤ)^j*s k+w k):ℝ)| ≤ (t:ℝ)^j * v k := by
    push_cast
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^j)]
    unfold v
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ ht'))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 3*((t:ℝ)^j*v k)*t^q := by gcongr
    _ = (t:ℝ)^(q+j)*(3*v k) := by rw [pow_add]; ring
    _ ≤ (d:ℝ)*B := mul_le_mul (by exact_mod_cast hd) hb (by positivity) (by positivity)

end TongWorld.ArithmeticCuts
