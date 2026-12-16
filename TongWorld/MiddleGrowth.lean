import TongWorld.MiddleDetect
import TongWorld.ParamLower
import TongWorld.PencilGrowth

/-! # Denominator bounds from two independent multipliers -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {n p t R m M r : ℕ} [NeZero n]

/-- Lower numerator for a class of denominators prime to p, for R ≤ n/2. -/
def middleLevel (n R : ℕ) : ℕ := min n ((3*(n-R)+5)/2)

theorem middle_lower (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R) (hb : 2*R ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^(middleLevel n R) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hl : 0 < middleLevel n R := by unfold middleLevel; omega
  have h : Pencil.ParamTest n R (n-(n-middleLevel n R)) (ZMod p) :=
    Pencil.param_test (ZMod p) hr hb (d:=n-middleLevel n R)
      (by unfold middleLevel; omega)
  rw [show n-(n-middleLevel n R) = middleLevel n R by unfold middleLevel; omega] at h
  exact Pencil.param_lower hn (by omega) hl h

theorem middle_growth (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hR : 2*R ≤ n) (hb : 3*R ≤ n+5) (hm : 2 ≤ m) (hd : p ∣ m)
    (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m R M r n := by
  have h := middle_lower hp hn hr hR
  rw [show middleLevel n R = n by unfold middleLevel; omega] at h
  obtain ⟨B,hB,he⟩ := h
  exact koszul_class_of_bounds hm hd hM hL hu (by omega) ⟨B,hB,he⟩
    (block_class_upper hm (by omega) (by omega) hM r)

/-- Every unit progression has unbounded overhead relative to the free
minimum, including at higher powers of p in the correction modulus. -/
theorem middle_gap (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hnr : 2*R ≤ n) (hb : 3*R ≤ n+5)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) m R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)) (𝓝[>] 0) atTop := by
  have hR : R < n := by omega
  obtain ⟨A,_,ha,_,hD⟩ := (middle_growth hp hn hr hnr hb hm hd hM hL hu).1
  have hpos : 0 < R := by omega
  obtain ⟨_,B,_,hb,hU⟩ := (cycle_rank_growth hm hpos hR).1
  have hl := (cycle_level_spec hm hpos hR).2.2
  exact block_ratio hpos (show cycleLevel n m R < n by omega) ha hb
    (fun ε he hle => ⟨(multi_minimum_spec (ZMod n) hpos hm Nat.one_pos 0 he).1.1,
      (hU ε he hle).2⟩)
    (fun ε he hle => (hD ε he hle).1)

theorem middle_forced (hp : p.Prime) (hn : n=p^t) (hr : 2 ≤ R)
    (hnr : 2*R ≤ n) (hb : 3*R ≤ n+5) (hm : 2 ≤ m) (hd : p ∣ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε :=
  block_force_of_gap hp hm (by omega) (fun _ hj => middle_gap hp hn hr hnr hb hm hd hp.pos dvd_rfl hj)

end TongWorld.ArithmeticCuts
