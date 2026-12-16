import TongWorld.DuoCriteria
import TongWorld.DuoLower
import TongWorld.ThirteenSplit

/-! # Arithmetic consequences of two-parameter contractions -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
variable {n R p e m M r L : ℕ} [NeZero n]

/-- Write k = n−R. The lower numerator reaches k+8 for k ≥ 8
and k+9 for k ≥ 10, capped by n. -/
theorem pair_window_lower (hp : p.Prime) (hn : n=p^e)
    (hL : 0 < L) (hl : L ≤ n)
    (h : (R+8 ≤ n ∧ R+L ≤ n+8) ∨ (R+10 ≤ n ∧ R+L ≤ n+9)) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^L := by
  letI : Fact p.Prime := ⟨hp⟩
  have hc : Pencil.DuoCriterion n R (n-L) (ZMod p) := by
    rcases h with h|h
    · exact Pencil.eight_criterion _ h.1 (by omega)
    · exact Pencil.nine_criterion _ h.1 (by omega)
  have ht : Pencil.DuoTest n R (n-(n-L)) (ZMod p) := Pencil.duo_test (by omega : R < n) (by omega) hc
  rw [show n-(n-L)=L by omega] at ht
  exact Pencil.duo_lower hn (by omega) hL ht

theorem pair_window_growth (hp : p.Prime) (hn : n=p^e) (hr : 0 < R)
    (hb : R+8 ≤ n) (hR : R ≤ 8 ∨ (R ≤ 9 ∧ R+10 ≤ n))
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m R M r n := by
  obtain ⟨C,hC,h⟩ := pair_window_lower (R:=R) hp hn (by omega : 0 < n) le_rfl (by omega)
  exact koszul_class_of_bounds hm hd hM hL hu hr ⟨C,hC,h⟩
    (block_class_upper hm hr (by omega) hM r)

/-- The only order below nineteen not handled here at rank nine
is sixteen. At seventeen the lower numerator is sixteen. -/
theorem pair_window_split (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 13 ∨ R ≤ 8 ∨ (R ≤ 9 ∧ n ≠ 16) ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  by_cases old : n ≤ 13 ∨ R ≤ 7 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2
  · exact thirteen_split hp hn hr hR old hM r
  split_ifs with h
  case neg => exact seed_char_growth hp hn hr hR hM h
  have h14 : n ≠ 14 := by
    intro he
    exact no_mixed_order hp hn (by decide : Nat.Prime 7) (by decide)
      (by rw [he]; decide) (by rw [he]; decide)
  have h15 : n ≠ 15 := no_fifteen hp hn
  have h18 : n ≠ 18 := by
    intro he
    exact no_mixed_order hp hn Nat.prime_three (by decide)
      (by rw [he]; decide) (by rw [he]; decide)
  have hL : 0 < splitLevel n R := by unfold splitLevel; omega
  have hle : splitLevel n R ≤ n := by unfold splitLevel; omega
  obtain ⟨B,hB,hb⟩ := pair_window_lower (R:=R) hp hn hL hle (by unfold splitLevel; omega)
  exact koszul_class_of_bounds hp.two_le dvd_rfl hM h.1 h.2 hr ⟨B,hB,hb⟩
    (split_level_upper hp hn hr hR hM r)

theorem pair_window_gap_iff (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 13 ∨ R ≤ 8 ∨ (R ≤ 9 ∧ n ≠ 16) ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2) (hM : 0 < M) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
      (p ∣ M ∧ ¬ p ∣ r) ∧ 5*R+3 ≤ 4*n := by
  rw [class_diverges_iff hp hn hr hR (pair_window_split hp hn hr hR hs hM r)]
  unfold splitLevel
  split_ifs with h
  · rw [and_iff_right h]
    omega
  · simp [h]

theorem pair_window_forced (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hs : n ≤ 13 ∨ R ≤ 8 ∨ (R ≤ 9 ∧ n ≠ 16) ∨ 3*R ≤ n+5) (hl : 5*R+3 ≤ 4*n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε :=
  block_force_of_gap hp hp.two_le hr (fun _ hu =>
    (pair_window_gap_iff hp hn hr (by omega) (by omega) hp.pos).mpr ⟨⟨dvd_rfl,hu⟩,hl⟩)

end TongWorld.ArithmeticCuts
