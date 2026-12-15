import TongWorld.BlockGap
import TongWorld.BlockRank

/-! # The two rank regimes at prime-power order -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n p e R M r : ℕ} [NeZero n]

/-- No condition on the class or the modulus of the progression. -/
theorem block_power_growth (hp : p.Prime) (ht : 0 < e) (hn : n=p^e)
    (hb : blockRank n ≤ R) (hR : R < n) (hM : 0 < M) (r : ℕ) :
    SpacingGrowth (ZMod n) p R M r := by
  have hnpos := NeZero.pos n
  have hs := block_rank_iff.mp hb
  have hr : 0 < R := by omega
  exact fixed_lift_growth hp.two_le hr (by rwa [ZMod.card]) hM
    (block_power_lift hp ht hn hr hR hs)

/-- A finite bound for the ratio to the unrestricted minimum. -/
theorem block_power_ratio (hp : p.Prime) (ht : 0 < e) (hn : n=p^e)
    (hb : blockRank n ≤ R) (hR : R < n) (hM : 0 < M) (r : ℕ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ) ≤ C := by
  obtain ⟨C,hCp,hc⟩ := (block_power_growth hp ht hn hb hR hM r).1
  obtain ⟨_,_,hu⟩ := (block_power_growth hp ht hn hb hR Nat.one_pos 0).1
  have hnpos := NeZero.pos n
  refine ⟨C*n,fun ε he hle => ?_⟩
  have hlo := (hu ε he hle).1
  rw [ZMod.card,div_le_iff₀ (by positivity)] at hlo
  have hx := (hc ε he hle).2
  change (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ)*ε ≤ C at hx
  let U := (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)
  have hz : 1 ≤ U*ε*n := hlo
  have hU : 0 < U := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h he.le)
      (Nat.cast_nonneg (α := ℝ) n)
    linarith only [this,hz]
  rw [div_le_iff₀ hU]
  apply le_of_mul_le_mul_right _ he
  exact hx.trans ((le_mul_of_one_le_right hCp.le hz).trans_eq (by unfold U; ring))

/-- A complete divergence test whenever the two rank ranges meet. -/
theorem block_gap_iff (hp : p.Prime) (ht : 0 < e) (hn : n=p^e)
    (hM : 0 < M) (hPM : p ∣ M) (hu : ¬ p ∣ r) (hr : 0 < R) (hR : R < n)
    (hc : 3*R < 2*n ∨ blockRank n ≤ R) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
        3*R < 2*n := by
  refine ⟨fun h => ?_,block_prime_gap hp hn hM hPM hu hr⟩
  rcases hc with hl|hb
  · exact hl
  obtain ⟨C,hC⟩ := block_power_ratio hp ht hn hb hR hM r
  obtain ⟨ε,hε,he,hl⟩ := ((h.eventually (eventually_gt_atTop C)).and
    ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and ((eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono
      nhdsWithin_le_nhds))).exists
  exact False.elim (not_lt.mpr (hC ε he hl.le) hε)

theorem block_small_gap (hp : p.Prime) (ht : 0 < e) (hn : n=p^e)
    (hM : 0 < M) (hPM : p ∣ M) (hu : ¬ p ∣ r) (hr : 0 < R) (hR : R < n)
    (hc : n ≤ 5 ∨ n = 8) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
        3*R < 2*n :=
  block_gap_iff hp ht hn hM hPM hu hr hR (by
    rw [block_rank_iff]
    rcases hc with h|h
    · interval_cases n <;> omega
    · omega)

end TongWorld.ArithmeticCuts
