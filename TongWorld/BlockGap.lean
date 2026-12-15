import TongWorld.BlockLower
import TongWorld.BlockBaseline
import TongWorld.BlockRatio

/-! # Divergence in unit classes and divisibility of the unrestricted minimum -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n m p e R M r : ℕ} [NeZero n]

omit [NeZero n] in
theorem block_level_gap (hr : 0 < R) :
    max R (n-R) < unitLevel n R ↔ 3*R < 2*n := by
  unfold unitLevel
  omega

/-- The period is a power of p, but m may contain other primes. -/
theorem block_gap (hp : p.Prime) (hn : n = p^e) (hm : p ∣ m)
    (hm' : 2 ≤ m) (hM : 0 < M) (hPM : p ∣ M) (hu : ¬ p ∣ r)
    (hr : 0 < R) (hR : R < n) (hl : cycleLevel n m R < unitLevel n R) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) m R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)) (𝓝[>] 0) atTop := by
  obtain ⟨_,B,_,hb,hU⟩ := (cycle_rank_growth hm' hr hR).1
  have hnpos := NeZero.pos n
  exact block_ratio hr hl (by positivity : 0 < 1/(n:ℝ)^unitLevel n R) hb
    (fun ε he hle => ⟨(multi_minimum_spec (ZMod n) hr hm' Nat.one_pos 0 he).1.1,
      (hU ε he hle).2⟩)
    (fun _ he _ => block_class_bound hp hn hm hm' hM hPM hu hr hR he)

/-- At m=p the degree comparison is exactly the strict two-thirds test. -/
theorem block_prime_gap (hp : p.Prime) (hn : n = p^e)
    (hM : 0 < M) (hPM : p ∣ M) (hu : ¬ p ∣ r)
    (hr : 0 < R) (hl : 3*R < 2*n) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop := by
  have hR : R < n := by omega
  apply block_gap hp hn dvd_rfl hp.two_le hM hPM hu hr hR
  rw [block_baseline_level hp hn hr hR, block_level_gap hr]
  exact hl

/-- If all nonzero classes modulo p have diverging cost relative to
the free minimum, that minimum eventually vanishes modulo p. -/
theorem block_force_of_gap (hp : p.Prime) (hm' : 2 ≤ m) (hr : 0 < R)
    (hg : ∀ r : ℕ, ¬ p ∣ r →
      Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) m R p r ε:ℝ) /
        (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)) (𝓝[>] 0) atTop) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε := by
  have h (j : Fin p) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ¬ p ∣ j.val → ¬ multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε ≡ j.val [MOD p] := by
    by_cases hj : p ∣ j.val
    · exact Eventually.of_forall fun _ hj' => (hj' hj).elim
    have ht := hg _ hj
    filter_upwards [ht.eventually (eventually_gt_atTop (1:ℝ)),self_mem_nhdsWithin]
      with ε hε he
    intro _ hx
    have hf := (multi_minimum_spec (ZMod n) hr hm' Nat.one_pos 0 he).1
    have hd := hf.1
    rw [lt_div_iff₀ (by positivity),one_mul,Nat.cast_lt] at hε
    refine (not_le.mpr hε) ?_
    exact Nat.sInf_le (s := {d | MultiFeasible (fun i j : ZMod n => i+j) m R d ε ∧
      d ≡ j.val [MOD p]}) ⟨hf,hx⟩
  filter_upwards [eventually_all.mpr h] with ε he
  let d := multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε
  have hx : d ≡ d%p [MOD p] := (Nat.mod_modEq _ _).symm
  exact (hx.dvd_iff dvd_rfl).mpr (Classical.byContradiction fun hu =>
    he ⟨d%p,Nat.mod_lt _ hp.pos⟩ hu hx)

/-- Every unrestricted minimizer is eventually divisible by p. -/
theorem block_forced (hp : p.Prime) (hn : n = p^e) (hm : p ∣ m)
    (hm' : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hl : cycleLevel n m R < unitLevel n R) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε := by
  exact block_force_of_gap hp hm' hr (fun _ hj =>
    block_gap hp hn hm hm' hp.pos dvd_rfl hj hr hR hl)

theorem block_prime_forced (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hl : 3*R < 2*n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε := by
  have hR : R < n := by omega
  apply block_forced hp hn dvd_rfl hp.two_le hr hR
  rw [block_baseline_level hp hn hr hR, block_level_gap hr]
  exact hl

end TongWorld.ArithmeticCuts
