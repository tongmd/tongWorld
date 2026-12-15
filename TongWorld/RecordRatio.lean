import TongWorld.RecordDenominators

/-! # The relative cost of coprime denominators for exact endpoint records -/

namespace TongWorld.ArithmeticCuts

variable {I H : Type*} [Fintype I] [DecidableEq I] [Group H] [MulAction H I]
    {m : ℕ} (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)

include ht hD

/-- For every positive tolerance the unrestricted problem admits every
candidate of the restricted problem, and both minima are attained. -/
theorem record_ratio_ge_one (hm : 2 ≤ m) {ε : ℝ} (he : 0 < ε) :
    1 ≤ (mergeMinimum D m ε true:ℝ) / mergeMinimum D m ε false := by
  have hf := (merge_minimum_spec o D ht hD hm he true).1
  have hp := (merge_minimum_spec o D ht hD hm he false).1.1
  exact (one_le_div (Nat.cast_pos.mpr hp)).mpr
    (Nat.cast_le.mpr (merge_minimum_le hf (by simp)))

private theorem scaled_record_ratio (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (k : ℕ) (hk : recordExponent (Fintype.card I) m true = Fintype.card I-1+k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ ε^k * ((mergeMinimum D m ε true:ℝ) / mergeMinimum D m ε false) ∧
      ε^k * ((mergeMinimum D m ε true:ℝ) / mergeMinimum D m ε false) ≤ b := by
  obtain ⟨a,b,ha,hb,hr⟩ := record_denominator_bounds o D ht hD hn hm true
  obtain ⟨c,d,hc,hd,hu⟩ := record_denominator_bounds o D ht hD hn hm false
  refine ⟨a/d,b/c,div_pos ha hd,div_pos hb hc,fun ε he hε => ?_⟩
  have h₁ := hr ε he hε
  have h₂ := hu ε he hε
  rw [hk] at h₁
  simp only [show recordExponent (Fintype.card I) m false = Fintype.card I-1 by
    simp [recordExponent]] at h₂
  have heq : ε^k * ((mergeMinimum D m ε true:ℝ) / mergeMinimum D m ε false) =
      ((mergeMinimum D m ε true:ℝ) * ε^(Fintype.card I-1+k)) /
      ((mergeMinimum D m ε false:ℝ) * ε^(Fintype.card I-1)) := by
    rw [Nat.add_comm (Fintype.card I-1) k,pow_add,← mul_assoc,
      mul_div_mul_right _ _ (by positivity),mul_comm _ (ε^k),mul_div_assoc]
  rw [heq]
  exact ⟨div_le_div₀ (ha.le.trans h₁.1) h₁.1 (hc.trans_le h₂.1) h₂.2,
    div_le_div₀ hb.le h₁.2 hc h₂.1⟩

/-- If the record count and modulus share a prime, the ratio has
two-sided bounds proportional to the reciprocal tolerance. -/
theorem record_ratio_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hnm : ¬ Nat.Coprime (Fintype.card I) m) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ ε * ((mergeMinimum D m ε true:ℝ) / mergeMinimum D m ε false) ∧
      ε * ((mergeMinimum D m ε true:ℝ) / mergeMinimum D m ε false) ≤ b := by
  have hk : recordExponent (Fintype.card I) m true = Fintype.card I-1+1 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card I)]
    simp [recordExponent,hnm]
  simpa only [pow_one] using scaled_record_ratio o D ht hD hn hm 1 hk

/-- Otherwise the coprimality requirement costs at most a constant
factor throughout the interval of tolerances. -/
theorem record_ratio_bounded (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hcop : Nat.Coprime (Fintype.card I) m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      1 ≤ (mergeMinimum D m ε true:ℝ) / mergeMinimum D m ε false ∧
      (mergeMinimum D m ε true:ℝ) / mergeMinimum D m ε false ≤ C := by
  obtain ⟨_,C,_,hC,h⟩ := scaled_record_ratio o D ht hD hn hm 0 (by simp [recordExponent,hcop])
  refine ⟨C,hC,fun ε he hu => ⟨record_ratio_ge_one o D ht hD hm he,?_⟩⟩
  simpa only [pow_zero,one_mul] using (h ε he hu).2

end TongWorld.ArithmeticCuts
