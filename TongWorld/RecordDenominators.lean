import TongWorld.RecordUpper
import TongWorld.RecordLower
import TongWorld.DenominatorExponent

/-! # Exact denominator exponents for every transitive endpoint merge -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
open scoped Classical

variable {I H : Type*} [Fintype I] [DecidableEq I] [Group H] [MulAction H I]
    {m : ℕ} (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)

include ht hD

theorem record_upper (hm : 2 ≤ m) (r : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible D m d ε ∧ (r = true → Nat.Coprime d m) ∧
        (d:ℝ)*ε^recordExponent (Fintype.card I) m r ≤ C := by
  letI := RecordMerge.recordGroup o D ht hD
  exact addition_upper I hm r

/-- For every positive tolerance the infimum is attained, even with the restriction. -/
theorem merge_minimum_spec (hm : 2 ≤ m) {ε : ℝ} (he : 0 < ε) (r : Bool) :
    MergeFeasible D m (mergeMinimum D m ε r) ε ∧
      (r = true → Nat.Coprime (mergeMinimum D m ε r) m) := by
  obtain ⟨_,_,h⟩ := record_upper o D ht hD hm r
  have hmin : 0 < min ε 1 := lt_min he one_pos
  obtain ⟨d,⟨hd,a,b,c,A,G,E,hq,htarget,hE⟩,hc,_⟩ := h _ hmin (min_le_right _ _)
  let S := {d | MergeFeasible D m d ε ∧ (r = true → Nat.Coprime d m)}
  refine Nat.sInf_mem (s := S) ⟨d,⟨hd,a,b,c,A,G,E,hq,htarget,hE.trans ?_⟩,hc⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmin.le (min_le_left _ _) 2) (by positivity)

/-- At fixed modulus and fixed record set, two positive constants suffice on the
entire interval of tolerances. The constants may depend on the group law. -/
theorem record_denominator_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) (r : Bool) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (mergeMinimum D m ε r:ℝ)*ε^recordExponent (Fintype.card I) m r ∧
      (mergeMinimum D m ε r:ℝ)*ε^recordExponent (Fintype.card I) m r ≤ b := by
  obtain ⟨C,hC,h⟩ := record_upper o D ht hD hm r
  let a : ℝ := 1 / (((m:ℝ)+1)*(Fintype.card I:ℝ)^2)^Fintype.card I
  have hi : 0 < Fintype.card I := by omega
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min (1/2) a,C,lt_min (by norm_num) ha,hC,fun ε he hu => ?_⟩
  obtain ⟨hf,hc⟩ := merge_minimum_spec o D ht hD hm he r
  obtain ⟨_,hg,hg',hb⟩ := h ε he (by linarith)
  refine ⟨?_,le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (merge_minimum_le hg hg')) (by positivity)) hb⟩
  unfold recordExponent
  split
  · exact (min_le_left _ _).trans (record_lower o D ht hD hn hm he hu hf)
  next hbad =>
    obtain ⟨hr,hnm⟩ := Classical.not_imp.mp hbad
    exact (min_le_right _ _).trans (record_coprime_lower o D ht hD hn hm he hnm (hc hr) hf)

theorem record_denominator_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) (r : Bool) :
    Tendsto (fun ε : ℝ => Real.log (mergeMinimum D m ε r:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (recordExponent (Fintype.card I) m r:ℝ)) := by
  obtain ⟨_,_,ha,hb,h⟩ := record_denominator_bounds o D ht hD hn hm r
  exact denominator_exponent (D := fun ε => mergeMinimum D m ε r) ha hb h

/-- The precision penalty diverges already on a single, fixed record set. -/
theorem record_denominator_ratio (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hnm : ¬ Nat.Coprime (Fintype.card I) m) :
    Tendsto (fun ε : ℝ => (mergeMinimum D m ε true:ℝ) / mergeMinimum D m ε false)
      (𝓝[>] 0) atTop := by
  obtain ⟨a,_,ha,_,hl⟩ := record_denominator_bounds o D ht hD hn hm true
  obtain ⟨_,b,_,hb,hu⟩ := record_denominator_bounds o D ht hD hn hm false
  simp only [show recordExponent (Fintype.card I) m true = Fintype.card I by
    simp [recordExponent,hnm]] at hl
  simp only [show recordExponent (Fintype.card I) m false = Fintype.card I-1 by
    simp [recordExponent]] at hu
  refine denominator_ratio (D := fun ε => mergeMinimum D m ε true)
    (E := fun ε => mergeMinimum D m ε false) (k := Fintype.card I-1) ha hb ?_
  intro ε he he'
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card I)]
  exact ⟨(hl ε he he').1,(merge_minimum_spec o D ht hD hm he false).1.1,(hu ε he he').2⟩

end TongWorld.ArithmeticCuts
