import TongWorld.SwitchGrowth
import TongWorld.FoldEleven
import TongWorld.NineteenSplit

/-! # Exponents in every progression through rank eleven -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
open private missing_orders from TongWorld.NineteenSplit
variable {n p e R m M r : ℕ} [NeZero n]

theorem eleven_window_lower (hp : p.Prime) (hn : n=p^e) (hk : R+12 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^(min n (n-R+11)) := by
  by_cases hR : R ≤ 10
  · exact ten_window_lower hp hn (by omega) (by omega) hk (by omega)
  by_cases hs : n = R+12
  · rw [show min n (n-R+11) = 23 by omega]
    exact switch_lower hp hn (by omega) hs
  letI : Fact p.Prime := ⟨hp⟩
  have ht : Pencil.DuoTest n R (n-(R-11)) (ZMod p) :=
    Pencil.duo_test (by omega) (by omega) (Pencil.fold_eleven _ (by omega) (by omega))
  rw [show n-(R-11) = min n (n-R+11) by omega] at ht
  exact Pencil.duo_lower hn (by omega) (by omega) ht

theorem rank_eleven_unit (hp : p.Prime) (hn : n = p^e) (hk : 23 ≤ n)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m 11 M r n := by
  obtain ⟨C,hC,h⟩ := eleven_window_lower (R:=11) hp hn (by omega)
  rw [show min n (n-11+11) = n by omega] at h
  exact koszul_class_of_bounds hm hd hM hL hu (by decide) ⟨C,hC,h⟩
    (block_class_upper hm (by decide) (by omega) hM r)

theorem switch_split (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 19 ∨ R ≤ 11 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  by_cases old : n ≤ 19 ∨ R ≤ 10 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2
  · exact nineteen_split hp hn hr hR old hM r
  have ne : n ≠ 22 := fun h => no_mixed_order hp hn (by decide : Nat.Prime 11)
    (by decide) (by rw [h]; decide) (by rw [h]; decide)
  have hk : 23 ≤ n := by
    by_contra! h
    have := missing_orders hp hn (by omega) (by omega)
    omega
  split_ifs with h
  case neg => exact seed_char_growth hp hn hr hR hM h
  rw [show splitLevel n R = n by unfold splitLevel; omega,show R = 11 by omega]
  exact rank_eleven_unit hp hn hk hp.two_le dvd_rfl hM h.1 h.2

theorem switch_gap_iff (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 19 ∨ R ≤ 11 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2) (hM : 0 < M) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
      (p ∣ M ∧ ¬ p ∣ r) ∧ 5*R+3 ≤ 4*n := by
  rw [class_diverges_iff hp hn hr hR (switch_split hp hn hr hR hs hM r)]
  unfold splitLevel
  split_ifs with h
  · rw [and_iff_right h]
    omega
  · simp [h]

theorem switch_forced (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hs : n ≤ 19 ∨ R ≤ 11 ∨ 3*R ≤ n+5) (hl : 5*R+3 ≤ 4*n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε :=
  block_force_of_gap hp hp.two_le hr (fun _ hu =>
    (switch_gap_iff hp hn hr (by omega) (by omega) hp.pos).mpr ⟨⟨dvd_rfl,hu⟩,hl⟩)

end TongWorld.ArithmeticCuts
