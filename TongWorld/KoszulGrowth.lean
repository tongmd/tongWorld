import TongWorld.KoszulLower
import TongWorld.BlockUpper
import TongWorld.BlockRatio
import TongWorld.ResidueClass

/-! # Exact rank-two cost of a unit class at prime-power order -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
variable {p n t m M r : ℕ} [NeZero n]

/-- Combine matching volume and upper bounds in a unit progression. -/
theorem koszul_class_of_bounds {R L : ℕ} (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M)
    (hL : p ∣ M) (hu : ¬ p ∣ r) (hr : 0 < R)
    (hlo : ∃ B : ℝ, 0 < B ∧ ∀ {d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε → 1 ≤ (d:ℝ)^R * (B*ε)^L)
    (hhi : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (multiMinimum (fun i j : ZMod n => i+j) m R M r ε:ℝ)^R * ε^L ≤ C) :
    ClassGrowth n m R M r L := by
  obtain ⟨B,hB,h⟩ := hlo
  obtain ⟨C,hC,hup⟩ := hhi
  let D := multiMinimum (fun i j : ZMod n => i+j) m R M r
  have hlo : 0 < 1/B^L := by positivity
  have hb (ε : ℝ) (he : 0 < ε) (hle : ε ≤ 1) :
      1/B^L ≤ (D ε:ℝ)^R * ε^L ∧ (D ε:ℝ)^R * ε^L ≤ C := by
    refine ⟨?_,hup ε he hle⟩
    obtain ⟨hf,hc⟩ := multi_minimum_spec (ZMod n) hr hm hM r he
    have hh := h hd (mt (hc.dvd_iff hL).mp hu) he hf
    rw [div_le_iff₀ (by positivity)]
    exact hh.trans_eq (by unfold D; ring)
  refine ⟨⟨_,_,hlo,hC,hb⟩,?_⟩
  have hlim := denominator_exponent (D := fun ε => D ε ^ R) (k := L)
    hlo hC (fun ε he hε => by simpa only [Nat.cast_pow] using hb ε he (by linarith))
  refine (hlim.div_const (R:ℝ)).congr' (Eventually.of_forall fun ε => ?_)
  dsimp only
  rw [Nat.cast_pow,Real.log_pow,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]

/-- The full period is necessary as well as sufficient at rank two
whenever the correction prime is forbidden in the denominator. -/
theorem koszul_growth (hp : p.Prime) (hn : n=p^t) (hn' : 4 ≤ n)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m 2 M r n := by
  obtain ⟨B,hB,h⟩ := koszul_lower hp hn hn'
  exact koszul_class_of_bounds hm hd hM hL hu (by decide) ⟨B,hB,h⟩
    (block_class_upper hm (by decide) (by omega) hM r)

/-- Every unit progression has unbounded overhead relative to the free
minimum, including at higher powers of p in the correction modulus. -/
theorem koszul_gap (hp : p.Prime) (hn : n=p^t) (hn' : 4 ≤ n)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) m 2 M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) m 2 1 0 ε:ℝ)) (𝓝[>] 0) atTop := by
  have hr : 2 < n := by omega
  obtain ⟨A,_,ha,_,hD⟩ := (koszul_growth hp hn hn' hm hd hM hL hu).1
  obtain ⟨_,B,_,hb,hU⟩ := (cycle_rank_growth hm (by decide : 0 < 2) hr).1
  have hl := (cycle_level_spec hm (by decide : 0 < 2) hr).2.2
  exact block_ratio (by decide : 0 < 2) (show cycleLevel n m 2 < n by omega) ha hb
    (fun ε he hle => ⟨(multi_minimum_spec (ZMod n) (by decide : 0 < 2) hm Nat.one_pos 0 he).1.1,
      (hU ε he hle).2⟩)
    (fun ε he hle => (hD ε he hle).1)

end TongWorld.ArithmeticCuts
