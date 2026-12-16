import TongWorld.DuoGrowth
import TongWorld.KeySixteen

/-! # All congruence classes through order sixteen and through rank nine -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
variable {p n e R M r : ℕ} [NeZero n]

/-- At ranks ten and eleven the rounded level is the same. The single
minor test allowing eleven summands therefore covers both ranks. -/
theorem sixteen_middle_classes (hr : 9 ≤ R) (hR : R ≤ 12)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth 16 2 R M r (if 2 ∣ M ∧ ¬ 2 ∣ r then splitLevel 16 R else max R (16-R)) := by
  have hp := Nat.prime_two
  have hn : 16 = 2^4 := by decide
  split_ifs with h
  case neg => exact seed_char_growth hp hn (by omega) (by omega) hM h
  refine koszul_class_of_bounds hp.two_le dvd_rfl hM h.1 h.2 (by omega) ?_
    (split_level_upper hp hn (by omega) (by omega) hM r)
  by_cases he : R = 9
  · rw [show splitLevel 16 R = 15 by unfold splitLevel; omega]
    obtain ⟨B,hB,hb⟩ := sixteen_nine_lower he.le
    exact ⟨B,hB,hb⟩
  by_cases hh : R ≤ 11
  · rw [show splitLevel 16 R = 14 by unfold splitLevel; omega]
    obtain ⟨B,hB,hb⟩ := sixteen_eleven_lower hh
    exact ⟨B,hB,hb⟩
  rw [show splitLevel 16 R = 13 by unfold splitLevel; omega]
  obtain ⟨B,hB,hb⟩ := sixteen_twelve_lower hR
  exact ⟨B,hB,hb⟩

theorem sixteen_split (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 16 ∨ R ≤ 9 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  by_cases old : n ≤ 13 ∨ R ≤ 8 ∨ (R ≤ 9 ∧ n ≠ 16) ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2
  · exact pair_window_split hp hn hr hR old hM r
  have h14 : n ≠ 14 := by
    intro h
    exact no_mixed_order hp hn (by decide : Nat.Prime 7) (by decide)
      (by rw [h]; decide) (by rw [h]; decide)
  have h15 : n ≠ 15 := no_fifteen hp hn
  have he : n = 16 := by omega
  have hd : 2 ∣ p^e := by rw [← hn,he]; decide
  have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow hd)
  subst p
  obtain rfl := he
  exact sixteen_middle_classes (by omega) (by omega) hM r

theorem sixteen_all_classes (hr : 0 < R) (hR : R < 16) (hM : 0 < M) (r : ℕ) :
    ClassGrowth 16 2 R M r (if 2 ∣ M ∧ ¬ 2 ∣ r then splitLevel 16 R else max R (16-R)) :=
  sixteen_split Nat.prime_two (by decide : 16 = 2^4) hr hR (.inl le_rfl) hM r

theorem sixteen_gap_iff (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 16 ∨ R ≤ 9 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2) (hM : 0 < M) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
      (p ∣ M ∧ ¬ p ∣ r) ∧ 5*R+3 ≤ 4*n := by
  rw [class_diverges_iff hp hn hr hR (sixteen_split hp hn hr hR hs hM r)]
  unfold splitLevel
  split_ifs with h
  · rw [and_iff_right h]
    omega
  · simp [h]

theorem sixteen_forced (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hs : n ≤ 16 ∨ R ≤ 9 ∨ 3*R ≤ n+5) (hl : 5*R+3 ≤ 4*n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε :=
  block_force_of_gap hp hp.two_le hr (fun _ hu =>
    (sixteen_gap_iff hp hn hr (by omega) (by omega) hp.pos).mpr ⟨⟨dvd_rfl,hu⟩,hl⟩)

end TongWorld.ArithmeticCuts
