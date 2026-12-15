import TongWorld.BinaryCoprimeUpper
import TongWorld.BinaryOddLower
import TongWorld.BinaryLeading

/-! # The leading constant of the coprime minimum at even modulus -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {m a : ℕ} {ε : ℝ}

private theorem binary_square_cost (he : 0 < ε)
    (h : Real.sqrt (3/4) + (m:ℝ)*ε ≤ (a:ℝ)*ε) :
    3*(a:ℝ)^2+(m:ℝ)^2 ≤ 4*((a:ℝ)^2)^2*ε^2 := by
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)
  have hc : 3 + 4*(m:ℝ)^2*ε^2 ≤ 4*((a:ℝ)*ε)^2 := by
    linarith only [hsq,hroot,show 0 ≤ Real.sqrt (3/4)*(m:ℝ)*ε by positivity]
  have h1 : 1 ≤ 4*((a:ℝ)*ε)^2 := by
    linarith only [hc,show 0 ≤ (m:ℝ)^2*ε^2 by positivity]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (a:ℝ)),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (m:ℝ))]

/-- Round √(3/4)/ε + m up to a representative of one modulo m.
The resulting square denominator is coprime to m. -/
theorem binary_coprime_window (hm : 2 ≤ m) (he : 0 < ε) :
    (cyclicMinimum 2 m ε true:ℝ)*ε^2 ≤ (Real.sqrt (3/4) + 2*(m:ℝ)*ε)^2 := by
  let u := Real.sqrt (3/4) / ε + (m:ℝ)
  let k := ⌈(u-1)/m⌉₊
  let a := 1 + m*k
  have ha : 0 < a := by unfold a; omega
  have hmod : a ≡ 1 [MOD m] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ a from ha)).mpr
    simp [a]
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith only [hm']
  have hu : 0 ≤ (u-1)/m := by
    apply div_nonneg _ hp.le
    unfold u
    linarith only [hm',show 0 ≤ Real.sqrt (3/4)/ε by positivity]
  have h₁ : u-1 ≤ (k:ℝ)*m := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₂ : (k:ℝ)*m < u-1+m := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hu) hp
    rwa [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h
  have ha' : (a:ℝ) = 1 + (k:ℝ)*m := by simp [a,mul_comm]
  have hlow : Real.sqrt (3/4) + (m:ℝ)*ε ≤ (a:ℝ)*ε := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [ha',h₁] : u ≤ (a:ℝ)) he.le
    unfold u at h
    rwa [add_mul,div_mul_cancel₀ _ he.ne'] at h
  have hhigh : (a:ℝ)*ε ≤ Real.sqrt (3/4) + 2*(m:ℝ)*ε := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [ha',h₂] : (a:ℝ) ≤ u+m) he.le
    unfold u at h
    rw [add_mul,add_mul,div_mul_cancel₀ _ he.ne'] at h
    linarith only [h]
  obtain ⟨hf,hc⟩ := binary_coprime_upper hm ha hmod (binary_square_cost he hlow)
  have hmin := cyclic_minimum_le (coprime := true) hf (fun _ => hc)
  calc
    _ ≤ (a:ℝ)^2 * ε^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hmin) (sq_nonneg _)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hhigh _

theorem binary_even_window (hm : 2 ≤ m) (hev : Even m) (he : 0 < ε) :
    3/4 ≤ (cyclicMinimum 2 m ε true:ℝ)*ε^2 ∧
      (cyclicMinimum 2 m ε true:ℝ)*ε^2 ≤ (Real.sqrt (3/4) + 2*(m:ℝ)*ε)^2 := by
  obtain ⟨hf,hc⟩ := (cyclic_radix_minimum (by decide : 0 < 2) hm he true).1
  have hodd := (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp hev) (hc rfl)).odd_of_right
  exact ⟨binary_odd_lower hev hodd hf,binary_coprime_window hm he⟩

/-- For every fixed even modulus the normalized coprime minimum tends to 3/4. -/
theorem binary_even_leading (hm : 2 ≤ m) (hev : Even m) :
    Tendsto (fun ε : ℝ => ε^2*(cyclicMinimum 2 m ε true:ℝ)) (𝓝[>] 0) (𝓝 (3/4)) := by
  have hzero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hupper : Tendsto (fun ε : ℝ => (Real.sqrt (3/4) + 2*(m:ℝ)*ε)^2)
      (𝓝[>] 0) (𝓝 (3/4)) := by
    simpa only [mul_zero,add_zero,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)] using
      ((hzero.const_mul (2*(m:ℝ))).const_add (Real.sqrt (3/4))).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    rw [mul_comm (ε^2)]
    exact (binary_even_window hm hev he).1
  · filter_upwards [self_mem_nhdsWithin] with ε he
    rw [mul_comm (ε^2)]
    exact (binary_even_window hm hev he).2

/-- The exact first-order ratio of the two minimum denominators at even modulus. -/
theorem binary_even_ratio (hm : 2 ≤ m) (hev : Even m) :
    Tendsto (fun ε : ℝ =>
      ε*((cyclicMinimum 2 m ε true:ℝ)/(cyclicMinimum 2 m ε false:ℝ)))
      (𝓝[>] 0) (𝓝 ((3/4)/Real.sqrt 2)) := by
  have hr := (binary_even_leading hm hev).div (binary_leading hm false (by simp))
    (by positivity)
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he' : ε ≠ 0 := (show 0 < ε from he).ne'
  simp only [Pi.div_apply]
  rw [sq,mul_assoc ε ε,mul_div_mul_left _ _ he',mul_div_assoc]

end TongWorld.ArithmeticCuts
