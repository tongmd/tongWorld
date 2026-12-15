import TongWorld.BinaryLeading
import TongWorld.BinaryRigidity

/-! # Exact binary denominator at small positive tolerance -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {m d : ℕ} {ε : ℝ}

/-- Below the eleven-unit threshold, the signed residue and the energy
inequality together characterize every feasible positive denominator. -/
theorem binary_feasible_iff (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1/12)
    (hs : 4*(d:ℝ)^2*ε^2 < 11) :
    CyclicFeasible 2 m d ε ↔ 0 < d ∧ 2 ≤ (d:ℝ)^2*ε^2 ∧
      ((m:ℤ) ∣ (d:ℤ)-2 ∨ (m:ℤ) ∣ (d:ℤ)+2) := by
  exact ⟨fun hf => ⟨hf.1,binary_rigidity hm he hu hf hs⟩,
    fun ⟨hd,herr,hmod⟩ => binary_signed_upper hm hd hmod herr⟩

/-- At mε ≤ 1/8, round √2/ε up to the first representative of ±2
modulo m. The same rule works for the coprime minimum when m is odd. -/
theorem binary_rounding (hm : 2 ≤ m) (he : 0 < ε) (hsmall : ε*(m:ℝ) ≤ 1/8)
    (r : Bool) (hc : r = true → Nat.Coprime 2 m) :
    cyclicMinimum 2 m ε r = binaryBudget m ε := by
  have hle := binary_minimum_le hm he r hc
  obtain ⟨hu,hs⟩ := binary_small_window hm he hsmall hle
  have hf := (cyclic_radix_minimum (by decide : 0 < 2) hm he r).1.1
  exact le_antisymm hle (Nat.sInf_le ((binary_feasible_iff hm he hu hs).mp hf))

theorem binary_eventual_rounding (hm : 2 ≤ m) (r : Bool)
    (hc : r = true → Nat.Coprime 2 m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, cyclicMinimum 2 m ε r = binaryBudget m ε := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  filter_upwards [Ioc_mem_nhdsGT (by positivity : (0:ℝ) < (1/8)/(m:ℝ))] with ε hε
  exact binary_rounding hm hε.1 ((le_div_iff₀ hp).mp hε.2) r hc

end TongWorld.ArithmeticCuts
