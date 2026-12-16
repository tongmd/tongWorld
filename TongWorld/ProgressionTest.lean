import TongWorld.ExponentRatio
import TongWorld.MultiRecords

/-! # A cyclic rank-one test separating two denominator progressions -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- With both order and correction modulus equal to k, only the second
progression permits a multiple of k. The exponents differ by one. -/
theorem progression_test {L r M s k : ℕ} (hL : 0 < L) (hM : 0 < M) (hk : 2 ≤ k)
    (hd : k ∣ L) (hbad : ¬ k ∣ r) (hgood : Nat.gcd k M ∣ s) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ ((multiMinimum (@cyclicDecoder k) k 1 L r ε:ℝ) /
        (multiMinimum (@cyclicDecoder k) k 1 M s ε:ℝ))*ε ∧
      ((multiMinimum (@cyclicDecoder k) k 1 L r ε:ℝ) /
        (multiMinimum (@cyclicDecoder k) k 1 M s ε:ℝ))*ε ≤ b := by
  have ha := cyclic_class_bounds hk hk hM s
  have hb := cyclic_class_bounds hk hk hL r
  rw [classExponent,Nat.gcd_eq_left (dvd_refl k),if_pos hgood] at ha
  rw [classExponent,Nat.gcd_eq_left (dvd_refl k),Nat.gcd_eq_left hd,if_neg hbad] at hb
  simp only [multi_one_minimum]
  exact exponent_ratio_bounds (by omega : 0 < k) ha hb

/-- The unscaled ratio diverges as the tolerance tends to zero from above. -/
theorem progression_unbounded {L r M s k : ℕ} (hL : 0 < L) (hM : 0 < M) (hk : 2 ≤ k)
    (hd : k ∣ L) (hbad : ¬ k ∣ r) (hgood : Nat.gcd k M ∣ s) :
    Tendsto (fun ε : ℝ => (multiMinimum (@cyclicDecoder k) k 1 L r ε:ℝ) /
      (multiMinimum (@cyclicDecoder k) k 1 M s ε:ℝ)) (𝓝[>] 0) atTop := by
  obtain ⟨a,_,ha,_,h⟩ := progression_test hL hM hk hd hbad hgood
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop ha)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)] with ε hε
  exact show a * ε⁻¹ ≤ _ from by
    rw [← div_eq_mul_inv,div_le_iff₀ hε.1]
    exact (h ε hε.1 hε.2).1

end TongWorld.ArithmeticCuts
