import TongWorld.OrderClasses
import TongWorld.ScaleGrid
import TongWorld.SupportedOrder

/-! # Residue classes after removing factors coprime to the correction modulus -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {I H : Type*} [Fintype I] [DecidableEq I] [Group H] [MulAction H I]
    {m L r : ℕ} {D : I → I → I} (o : I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
include ht hD

/-- Start with a grid Nq at modulus mL, so q is coprime to L.
A fixed multiplier congruent to one modulo m removes the entire
factor of N coprime to m at a constant cost in precision. -/
theorem record_supported_witness (hm : 2 ≤ m) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible D m d ε ∧
        Nat.gcd d L = Nat.gcd (supportedOrder (Fintype.card I) m) L ∧
        (d:ℝ)*ε^(Fintype.card I-1) ≤ C := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨o⟩
  obtain ⟨u,hu,hcop⟩ := supported_order_split hn (by omega : 0 < m)
  have hp : 0 < u := Nat.pos_of_mul_pos_right (hu ▸ hn)
  obtain ⟨c,hc,huc,hr⟩ := strip_multiplier hm hcop
  have hc' : (0:ℝ) < c := Nat.cast_pos.mpr hc
  obtain ⟨C,hC,h⟩ := record_factored_upper o D ht hD (hm.trans (Nat.le_mul_of_pos_right _ hL))
  refine ⟨C*(c:ℝ)^(Fintype.card I-1),by positivity,fun ε he hε => ?_⟩
  have hle : ε/(c:ℝ) ≤ 1 :=
    (div_le_one hc').mpr (hε.trans (show (1:ℝ) ≤ c by exact_mod_cast hc))
  obtain ⟨q,hf,hq,hb⟩ := h _ (div_pos he hc') hle
  have hqL := Nat.Coprime.of_dvd_right (dvd_mul_left L m) hq
  let d := supportedOrder (Fintype.card I) m*q
  have hd : Fintype.card I*q = u*d := by
    unfold d
    rw [← mul_assoc,← hu]
  have hf' := grid_reduce_modulus (dvd_mul_right m L) hf
  rw [hd] at hf'
  refine ⟨d,grid_strip hc huc hr hf',hqL.gcd_mul_right_cancel _,?_⟩
  have hmin : d ≤ Fintype.card I*q := hd.symm ▸ Nat.le_mul_of_pos_left d hp
  have hs := mul_le_mul_of_nonneg_right hb (pow_nonneg hc'.le (Fintype.card I-1))
  rw [mul_assoc,← mul_pow,div_mul_cancel₀ _ hc'.ne'] at hs
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin) (by positivity)).trans hs

/-- A residue containing the supported part shared with L attains
the unrestricted exponent at every positive period. -/
theorem record_supported_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : Nat.gcd (supportedOrder (Fintype.card I) m) L ∣ r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum D m L r ε:ℝ)*ε^(Fintype.card I-1) ∧
      (classMinimum D m L r ε:ℝ)*ε^(Fintype.card I-1) ≤ b := by
  obtain ⟨C,hC,h⟩ := record_supported_witness o ht hD hm hL
  refine ⟨1/2,C*L,by norm_num,by positivity,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hg,hb⟩ := h ε he (by linarith)
  exact ⟨record_lower o D ht hD hn hm he hu (class_minimum_spec o ht hD hm hL r he).1,
    class_lift_bound hL he hf (hg.symm ▸ hr) hb⟩

theorem record_supported_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hr : Nat.gcd (supportedOrder (Fintype.card I) m) L ∣ r) :
    Tendsto (fun ε : ℝ => Real.log (classMinimum D m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 ((Fintype.card I:ℝ)-1)) := by
  obtain ⟨_,_,ha,hb,h⟩ := record_supported_bounds o ht hD hn hm hL hr
  simpa only [Nat.cast_sub (by omega : 1 ≤ Fintype.card I),Nat.cast_one] using
    denominator_exponent (D := classMinimum D m L r) ha hb h

end TongWorld.ArithmeticCuts
