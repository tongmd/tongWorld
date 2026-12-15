import TongWorld.PencilDetect
import TongWorld.KoszulGrowth
import TongWorld.BlockGap

/-! # Exact unit exponents for a linear range of ranks -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n p t R m M r : ℕ} [NeZero n]

/-- The base and lifts are uniform over all denominators prime to p. -/
theorem pencil_lower (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : 3*R ≤ n+2) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^n := by
  letI : Fact p.Prime := ⟨hp⟩
  exact TriCut.tri_full_lower hn (Pencil.full _ hr hb)

theorem pencil_growth (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : 3*R ≤ n+2) (hm : 2 ≤ m) (hd : p ∣ m)
    (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m R M r n := by
  obtain ⟨B,hB,h⟩ := pencil_lower hp hn hr hb
  exact koszul_class_of_bounds hm hd hM hL hu (by omega) ⟨B,hB,h⟩
    (block_class_upper hm (by omega) (by omega) hM r)

/-- Every unit progression has unbounded overhead relative to the free
minimum, including at higher powers of p in the correction modulus. -/
theorem pencil_gap (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : 3*R ≤ n+2)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) m R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)) (𝓝[>] 0) atTop := by
  have hR : R < n := by omega
  obtain ⟨A,_,ha,_,hD⟩ := (pencil_growth hp hn hr hb hm hd hM hL hu).1
  have hpos : 0 < R := by omega
  obtain ⟨_,B,_,hb,hU⟩ := (cycle_rank_growth hm hpos hR).1
  have hl := (cycle_level_spec hm hpos hR).2.2
  exact block_ratio hpos (show cycleLevel n m R < n by omega) ha hb
    (fun ε he hle => ⟨(multi_minimum_spec (ZMod n) hpos hm Nat.one_pos 0 he).1.1,
      (hU ε he hle).2⟩)
    (fun ε he hle => (hD ε he hle).1)

theorem pencil_forced (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hb : 3*R ≤ n+2) (hm : 2 ≤ m) (hd : p ∣ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε :=
  block_force_of_gap hp hm (by omega) (fun _ hj => pencil_gap hp hn hr hb hm hd hp.pos dvd_rfl hj)

end TongWorld.ArithmeticCuts
