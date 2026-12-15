import TongWorld.RecordDenominators
import TongWorld.FixedCyclicBounds

/-! Concrete checks for fixed finite endpoint sets and both denominator conventions. -/

open TongWorld TongWorld.ArithmeticCuts Filter Topology
namespace TongWorld.RecordExamples

theorem binary_limit {m : ℕ} (hm : 2 ≤ m) (r : Bool) :
    Tendsto (fun ε : ℝ => Real.log (cyclicMinimum 2 m ε r : ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (recordExponent 2 m r : ℝ)) := by
  simpa only [cyclic_minimum_eq_merge, Fintype.card_fin] using
    record_denominator_limit (0 : Fin 2) cyclicDecoder (cyclicDecoder_reach 2)
      (cyclicDecoder_exact 2) (by simp) hm r

theorem binary_two_unrestricted : Tendsto (fun ε : ℝ => Real.log (cyclicMinimum 2 2 ε false : ℝ) / Real.log ε⁻¹)
    (𝓝[>] 0) (𝓝 1) := by
  simpa only [show recordExponent 2 2 false = 1 by decide, Nat.cast_one] using
    binary_limit (m := 2) (by decide) false

theorem binary_two_restricted : Tendsto (fun ε : ℝ => Real.log (cyclicMinimum 2 2 ε true : ℝ) / Real.log ε⁻¹)
    (𝓝[>] 0) (𝓝 2) := by
  simpa only [show recordExponent 2 2 true = 2 by decide, Nat.cast_ofNat] using
    binary_limit (m := 2) (by decide) true

theorem binary_three_limit (r : Bool) : Tendsto (fun ε : ℝ => Real.log (cyclicMinimum 2 3 ε r : ℝ) / Real.log ε⁻¹)
    (𝓝[>] 0) (𝓝 1) := by
  simpa only [show recordExponent 2 3 r = 1 by cases r <;> decide, Nat.cast_one] using
    binary_limit (m := 3) (by decide) r

theorem binary_two {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/3) :
    (1/2 ≤ (cyclicMinimum 2 2 ε false : ℝ)*ε ∧
      (cyclicMinimum 2 2 ε false : ℝ)*ε ≤ 12) ∧
    (1/144 ≤ (cyclicMinimum 2 2 ε true : ℝ)*ε^2 ∧
      (cyclicMinimum 2 2 ε true : ℝ)*ε^2 ≤ 36) := by
  constructor
  · have h := fixed_cyclic_bounds (N := 2) (m := 2) (by decide) (by decide) he hu false (by simp)
    norm_num at h
    exact h
  · have h := fixed_cyclic_coprime_bounds (N := 2) (m := 2)
      (by decide) (by decide) he hu (by decide)
    norm_num at h
    exact h

theorem binary_three {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/3) (r : Bool) :
    1/2 ≤ (cyclicMinimum 2 3 ε r : ℝ)*ε ∧ (cyclicMinimum 2 3 ε r : ℝ)*ε ≤ 14 := by
  have h := fixed_cyclic_bounds (N := 2) (m := 3) (by decide) (by decide) he hu r
    (fun _ => by decide)
  norm_num at h
  exact h

theorem binary_ratio {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/3) :
    let ratio := (cyclicMinimum 2 2 ε true : ℝ) / (cyclicMinimum 2 2 ε false : ℝ)
    1/1728 ≤ ε * ratio ∧ ε * ratio ≤ 72 := by
  have h := fixed_cyclic_ratio_bounds (N := 2) (m := 2)
    (by decide) (by decide) he hu (by decide)
  norm_num at h
  exact h

/-- Below this threshold the unrestricted minimum has to use the common prime. -/
theorem binary_even {ε : ℝ} (he : 0 < ε) (hu : ε < 1/1728) :
    2 ∣ cyclicMinimum 2 2 ε false := by
  by_contra hodd
  have hfeas := (merge_minimum_spec (0 : Fin 2) cyclicDecoder (cyclicDecoder_reach 2)
    (cyclicDecoder_exact 2) (m := 2) (by decide) he false).1
  rw [← cyclic_minimum_eq_merge] at hfeas
  have hlow := record_pencil_lower (0 : Fin 2) cyclicDecoder (cyclicDecoder_reach 2)
    (cyclicDecoder_exact 2) Nat.prime_two (by simp) (dvd_refl 2) hodd he.le hfeas
  rw [Fintype.card_fin] at hlow
  push_cast at hlow
  have hhigh := (binary_two he (by linarith)).1.2
  linarith only [hlow, hu, mul_le_mul_of_nonneg_right hhigh he.le]

/-- Two binary coordinates have four points and every element doubles to zero. -/
abbrev V := Fin 2 × Fin 2

theorem klein_exponent_two : Fintype.card V = 4 ∧ ∀ x : V, x + x = 0 := by decide

/-- The last bit is invisible to the endpoint action. -/
abbrev H := Multiplicative (V × Fin 2)

local instance : MulAction H V where
  smul g x := g.toAdd.1 + x
  one_smul x := show (0 : V) + x = x from zero_add _
  mul_smul g h x := show g.toAdd.1 + h.toAdd.1 + x = g.toAdd.1 + (h.toAdd.1 + x)
    from add_assoc _ _ _

theorem invisible_element : ∃ h : H, h ≠ 1 ∧ ∀ x : V, h • x = x := by
  refine ⟨Multiplicative.ofAdd (0,1), by decide, fun x => ?_⟩
  exact zero_add x

def merge (x y : V) := x + y

theorem reach : Function.Surjective (fun g : H => g • (0 : V)) := by
  intro x
  exact ⟨Multiplicative.ofAdd (x,0),add_zero x⟩

theorem exact_merge : RecordMerge.Exact H (0 : V) merge := by
  intro g h
  change (g.toAdd.1 + 0) + (h.toAdd.1 + 0) = (g.toAdd.1 + h.toAdd.1) + 0 ∧
    (g.toAdd.1 + 0) + (h.toAdd.1 + 0) = (h.toAdd.1 + g.toAdd.1) + 0
  simp [add_comm]

theorem klein_limit {m : ℕ} (hm : 2 ≤ m) (r : Bool) :
    Tendsto (fun ε : ℝ => Real.log (mergeMinimum merge m ε r : ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (recordExponent 4 m r : ℝ)) := by
  simpa only [show Fintype.card V = 4 by decide] using
    record_denominator_limit 0 merge reach exact_merge (by decide) hm r

theorem klein_two_unrestricted : Tendsto (fun ε : ℝ => Real.log (mergeMinimum merge 2 ε false : ℝ) / Real.log ε⁻¹)
    (𝓝[>] 0) (𝓝 3) := by
  simpa only [show recordExponent 4 2 false = 3 by decide, Nat.cast_ofNat] using
    klein_limit (m := 2) (by decide) false

theorem klein_two_restricted : Tendsto (fun ε : ℝ => Real.log (mergeMinimum merge 2 ε true : ℝ) / Real.log ε⁻¹)
    (𝓝[>] 0) (𝓝 4) := by
  simpa only [show recordExponent 4 2 true = 4 by decide, Nat.cast_ofNat] using
    klein_limit (m := 2) (by decide) true

theorem klein_three (r : Bool) : Tendsto (fun ε : ℝ => Real.log (mergeMinimum merge 3 ε r : ℝ) / Real.log ε⁻¹)
    (𝓝[>] 0) (𝓝 3) := by
  simpa only [show recordExponent 4 3 r = 3 by cases r <;> decide, Nat.cast_ofNat] using
    klein_limit (m := 3) (by decide) r

theorem klein_ratio : Tendsto (fun ε : ℝ => (mergeMinimum merge 2 ε true : ℝ) / mergeMinimum merge 2 ε false)
    (𝓝[>] 0) atTop :=
  record_denominator_ratio 0 merge reach exact_merge (by decide) (by decide) (by decide)

theorem klein_attainment {ε : ℝ} (he : 0 < ε) :
    MergeFeasible merge 2 (mergeMinimum merge 2 ε true) ε ∧
    Nat.Coprime (mergeMinimum merge 2 ε true) 2 := by
  obtain ⟨hf,hc⟩ := merge_minimum_spec 0 merge reach exact_merge (m := 2) (by decide) he true
  exact ⟨hf,hc rfl⟩

end TongWorld.RecordExamples
