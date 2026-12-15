import TongWorld.MultiClasses
import TongWorld.MultiLower
import TongWorld.MultiSpacing
import TongWorld.TableLiftProduct
import TongWorld.DenominatorExponent

/-! # Sharp precision exponents at divisor ranks and above half rank -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {R n m L r : ℕ}

/-- Even allowing an arbitrary clearing denominator, exact agreement
modulo the integral corrections requires order-many summands. -/
theorem multi_exact_iff (hm : 2 ≤ m) :
    (∃ d, MultiFeasible (fun i j : I => i+j) m R d 0) ↔ Fintype.card I ≤ R :=
  ⟨fun ⟨_,h⟩ => multi_exact_lower hm h,
    fun h => ⟨1,multi_promote h (multi_exact_upper I hm)⟩⟩

/-- One summand suffices to ensure existence in every residue class. -/
theorem multi_minimum_spec (hR : 0 < R) (hm : 2 ≤ m) (hL : 0 < L)
    (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    let D := fun i j : I => i+j
    MultiFeasible D m R (multiMinimum D m R L r ε) ε ∧
    multiMinimum D m R L r ε ≡ r [MOD L] := by
  obtain ⟨_,_,h⟩ := multi_class_full I (R := 1) (n := Fintype.card I)
    Nat.one_pos (one_mul _).symm hm hL r
  have hp : 0 < min ε 1 := lt_min he one_pos
  obtain ⟨d,hf,hr,_⟩ := h _ hp (min_le_right _ _)
  obtain ⟨hd,a,b,c,A,G,E,ha,hg,hE⟩ := multi_promote hR hf
  intro D
  refine Nat.sInf_mem (s := {t | MultiFeasible D m R t ε ∧ t ≡ r [MOD L]})
    ⟨d,⟨hd,a,b,c,A,G,E,ha,hg,hE.trans ?_⟩,hr⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (min_le_left _ _) 2) (by positivity)

theorem multi_class_bounds (hR : 0 < R) (hn : Fintype.card I = R*n)
    (hm : 2 ≤ m) (hL : 0 < L) (hr : Nat.gcd (supportedOrder n m) L ∣ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      1/2 ≤ (multiMinimum (fun i j : I => i+j) m R L r ε:ℝ)*ε^(n-1) ∧
      (multiMinimum (fun i j : I => i+j) m R L r ε:ℝ)*ε^(n-1) ≤ C := by
  obtain ⟨C,hC,h⟩ := multi_class_upper I hR hn hm hL hr
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hd,hb⟩ := h ε he hu
  have hle : multiMinimum (fun i j : I => i+j) m R L r ε ≤ d :=
    Nat.sInf_le (s := {u | MultiFeasible (fun i j : I => i+j) m R u ε ∧ u ≡ r [MOD L]})
      ⟨hf,hd⟩
  exact ⟨multi_lower hR hn hm he hu (multi_minimum_spec I hR hm hL r he).1,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)).trans hb⟩

theorem multi_class_limit (hR : 0 < R) (hn : Fintype.card I = R*n)
    (hm : 2 ≤ m) (hL : 0 < L) (hr : Nat.gcd (supportedOrder n m) L ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (multiMinimum (fun i j : I => i+j) m R L r ε:ℝ) /
      Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((n-1:ℕ):ℝ)) := by
  obtain ⟨C,hC,h⟩ := multi_class_bounds I hR hn hm hL hr
  exact denominator_exponent (by norm_num : (0:ℝ) < 1/2) hC
    (fun ε he hu => h ε he (by linarith))

/-- Period one removes all residue restrictions. -/
theorem multi_exponent (hR : 0 < R) (hd : R ∣ Fintype.card I) (hm : 2 ≤ m) :
    Tendsto (fun ε : ℝ => Real.log (multiMinimum (fun i j : I => i+j) m R 1 0 ε:ℝ) /
      Real.log ε⁻¹) (𝓝[>] 0) (𝓝 ((Fintype.card I / R - 1:ℕ):ℝ)) :=
  multi_class_limit I hR (Nat.mul_div_cancel' hd).symm hm Nat.one_pos (dvd_zero _)

/-- For even order and every rank between half the order and the full
order, excluding the latter, the exponent is one. -/
theorem multi_half_bounds (hN : 2 ∣ Fintype.card I) (hR : Fintype.card I ≤ 2*R)
    (hl : R < Fintype.card I) (hm : 2 ≤ m) (hL : 0 < L)
    (hr : Nat.gcd (supportedOrder 2 m) L ∣ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      1/(Fintype.card I:ℝ) ≤ (multiMinimum (fun i j : I => i+j) m R L r ε:ℝ)*ε ∧
      (multiMinimum (fun i j : I => i+j) m R L r ε:ℝ)*ε ≤ C := by
  obtain ⟨k,hk⟩ := hN
  have hk' : 0 < k := by omega
  obtain ⟨C,hC,h⟩ := multi_class_upper I hk' (hk.trans (Nat.mul_comm _ _)) hm hL hr
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hd,hb⟩ := h ε he hu
  have hle : multiMinimum (fun i j : I => i+j) m R L r ε ≤ d :=
    Nat.sInf_le (s := {u | MultiFeasible (fun i j : I => i+j) m R u ε ∧ u ≡ r [MOD L]})
      ⟨multi_promote (by omega) hf,hd⟩
  rw [show 2-1 = (1:ℕ) by decide,pow_one] at hb
  exact ⟨multi_spacing hm he hl (multi_minimum_spec I (by omega : 0 < R) hm hL r he).1,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) he.le).trans hb⟩

end TongWorld.ArithmeticCuts
