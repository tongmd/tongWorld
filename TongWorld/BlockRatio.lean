import Mathlib.Topology.Instances.Real.Lemmas

/-! # Separation of two denominator scales by their exponents -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- A gap in the powers of the tolerance forces an unbounded ratio,
even without monotonicity of the integer-valued denominators. -/
theorem block_ratio {U D : ℝ → ℕ} {L K R : ℕ} {A B : ℝ}
    (hr : 0 < R) (hl : L < K) (ha : 0 < A) (hb : 0 < B)
    (hU : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < U ε ∧ (U ε:ℝ)^R * ε^L ≤ B)
    (hD : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → A ≤ (D ε:ℝ)^R * ε^K) :
    Tendsto (fun ε : ℝ => (D ε:ℝ)/(U ε:ℝ)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let c := max b 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hp : 0 < c^R * B := mul_pos (pow_pos hc _) hb
  have hδ := lt_min (show (0:ℝ) < 1 from zero_lt_one) (div_pos ha hp)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with ε hε he
  change 0 < ε at hε
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  obtain ⟨hu,hup⟩ := hU ε hε he₁.le
  refine (le_max_left b 1).trans ((le_div_iff₀ (Nat.cast_pos.mpr hu)).mpr ?_)
  by_contra! h
  have hpow : ε^K = ε^L * ε^(K-L) := by rw [← pow_add,Nat.add_sub_of_le hl.le]
  have hsmall := (lt_div_iff₀ hp).mp
    ((pow_le_of_le_one hε.le he₁.le (Nat.sub_pos_of_lt hl).ne').trans_lt he₂)
  refine (lt_irrefl A) ?_
  calc
    A ≤ (D ε:ℝ)^R * ε^K := hD ε hε he₁.le
    _ < (c * (U ε:ℝ))^R * ε^K :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h (Nat.cast_nonneg _) hr.ne') (pow_pos hε _)
    _ = ε^(K-L) * (c^R * ((U ε:ℝ)^R * ε^L)) := by
      rw [mul_pow,hpow,← mul_assoc,mul_comm _ (ε^(K-L)),mul_assoc (c^R)]
    _ ≤ ε^(K-L) * (c^R * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup (pow_pos hc _).le) (pow_pos hε _).le
    _ < A := hsmall

end TongWorld.ArithmeticCuts
