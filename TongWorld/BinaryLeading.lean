import TongWorld.BinaryBudget
import TongWorld.BinaryLower

/-! # The leading constant for the binary addition denominator -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {m : ℕ} {ε : ℝ}

/-- The finite difference from the limiting constant is strictly less than mε. -/
theorem binary_window (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1/12)
    (r : Bool) (hc : r = true → Nat.Coprime 2 m) :
    Real.sqrt 2 ≤ ε*(cyclicMinimum 2 m ε r:ℝ) ∧
      ε*(cyclicMinimum 2 m ε r:ℝ) < Real.sqrt 2 + ε*m := by
  have hf := (cyclic_radix_minimum (by decide : 0 < 2) hm he r).1.1
  refine ⟨(div_le_iff₀' he).mp ((binary_scale_iff he).mp (binary_sharp_lower hm he hu hf)),?_⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (binary_minimum_le hm he r hc))
    he.le).trans_lt (binaryBudget_window hm he).2

/-- Both denominator conventions have leading constant √2 when the
modulus is odd. The unrestricted statement holds for every modulus ≥ 2. -/
theorem binary_leading (hm : 2 ≤ m) (r : Bool) (hc : r = true → Nat.Coprime 2 m) :
    Tendsto (fun ε : ℝ => ε*(cyclicMinimum 2 m ε r:ℝ)) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  have hzero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hupper : Tendsto (fun ε : ℝ => Real.sqrt 2 + ε*m) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    simpa only [zero_mul, add_zero] using (hzero.mul_const (m:ℝ)).const_add (Real.sqrt 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/12)] with ε hε
    exact (binary_window hm hε.1 hε.2 r hc).1
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/12)] with ε hε
    exact (binary_window hm hε.1 hε.2 r hc).2.le

end TongWorld.ArithmeticCuts
