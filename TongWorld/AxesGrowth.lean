import TongWorld.AxesVolume
import TongWorld.KoszulGrowth
import TongWorld.BlockGap

/-! # Exact unit exponents when the period is large relative to the rank -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n p t R m M r : ℕ} [NeZero n]

/-- The base and lifts are uniform over all denominators prime to p. -/
theorem axes_lower (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : R + R^2 / 2 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^n := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn' := NeZero.pos n
  have hp' := hp.pos
  exact koszul_transfer (K:=2*(n:ℝ)*((p:ℝ)*n)^3) hp hn (by positivity)
    (fun hd hu hδ => axes_volume hr hb hd hu hδ)

omit [NeZero n] in
theorem axes_short (hr : 2 ≤ R) (hb : R + R^2 / 2 ≤ n) : R < n := by
  have h : 2*R ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hr
  omega

theorem axes_growth (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : R + R^2 / 2 ≤ n) (hm : 2 ≤ m) (hd : p ∣ m)
    (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m R M r n := by
  obtain ⟨B,hB,h⟩ := axes_lower hp hn hr hb
  exact koszul_class_of_bounds hm hd hM hL hu (by omega) ⟨B,hB,h⟩
    (block_class_upper hm (by omega) (axes_short hr hb) hM r)

/-- Every unit progression has unbounded overhead relative to the free
minimum, including at higher powers of p in the correction modulus. -/
theorem axes_gap (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : R + R^2 / 2 ≤ n)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) m R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)) (𝓝[>] 0) atTop := by
  have hR := axes_short hr hb
  have hr' : 0 < R := by omega
  obtain ⟨A,_,ha,_,hD⟩ := (axes_growth hp hn hr hb hm hd hM hL hu).1
  obtain ⟨_,B,_,hb,hU⟩ := (cycle_rank_growth hm hr' hR).1
  have hl := (cycle_level_spec hm hr' hR).2.2
  exact block_ratio hr' (show cycleLevel n m R < n by omega) ha hb
    (fun ε he hle => ⟨(multi_minimum_spec (ZMod n) hr' hm Nat.one_pos 0 he).1.1,
      (hU ε he hle).2⟩)
    (fun ε he hle => (hD ε he hle).1)

theorem axes_forced (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : R + R^2 / 2 ≤ n) (hm : 2 ≤ m) (hd : p ∣ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε :=
  block_force_of_gap hp hm (by omega) (fun _ hj => axes_gap hp hn hr hb hm hd hp.pos dvd_rfl hj)

end TongWorld.ArithmeticCuts
