import TongWorld.SixteenSplit
import TongWorld.KeySeventeen
import TongWorld.SeventeenFinalBank

/-! # Exact progression exponents through order seventeen -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
variable {p n e R M r : ℕ} [NeZero n]

theorem seventeen_middle_classes (hr : 10 ≤ R) (hR : R ≤ 13)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth 17 17 R M r (if 17 ∣ M ∧ ¬ 17 ∣ r then splitLevel 17 R else max R (17-R)) := by
  have hp : Nat.Prime 17 := by decide
  have hn := (pow_one 17).symm
  split_ifs with h
  case neg => exact seed_char_growth hp hn (by omega) (by omega) hM h
  refine koszul_class_of_bounds hp.two_le dvd_rfl hM h.1 h.2 (by omega) ?_
    (split_level_upper hp hn (by omega) (by omega) hM r)
  by_cases he : R = 10
  · rw [show splitLevel 17 R = 16 by unfold splitLevel; omega]
    obtain ⟨B,hB,hb⟩ := seventeen_ten_lower he.le
    exact ⟨B,hB,hb⟩
  by_cases hh : R = 11
  · rw [show splitLevel 17 R = 15 by unfold splitLevel; omega]
    obtain ⟨B,hB,hb⟩ := seventeen_eleven_lower hh.le
    exact ⟨B,hB,hb⟩
  rw [show splitLevel 17 R = 14 by unfold splitLevel; omega]
  obtain ⟨B,hB,hb⟩ := seventeen_thirteen_lower hR
  exact ⟨B,hB,hb⟩

theorem seventeen_split (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 17 ∨ R ≤ 9 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  by_cases old : n ≤ 16 ∨ R ≤ 9 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2
  · exact sixteen_split hp hn hr hR old hM r
  have he : n = 17 := by omega
  have h₁₇ : Nat.Prime 17 := by decide
  have hd : 17 ∣ p^e := by rw [← hn,he]
  have he' := (Nat.prime_dvd_prime_iff_eq h₁₇ hp).mp (h₁₇.dvd_of_dvd_pow hd)
  subst p
  obtain rfl := he
  exact seventeen_middle_classes (by omega) (by omega) hM r

theorem seventeen_all_classes (hr : 0 < R) (hR : R < 17) (hM : 0 < M) (r : ℕ) :
    ClassGrowth 17 17 R M r (if 17 ∣ M ∧ ¬ 17 ∣ r then splitLevel 17 R else max R (17-R)) :=
  seventeen_split (by decide) (pow_one 17).symm hr hR (.inl le_rfl) hM r

theorem seventeen_gap_iff (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 17 ∨ R ≤ 9 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2) (hM : 0 < M) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
      (p ∣ M ∧ ¬ p ∣ r) ∧ 5*R+3 ≤ 4*n := by
  rw [class_diverges_iff hp hn hr hR (seventeen_split hp hn hr hR hs hM r)]
  unfold splitLevel
  split_ifs with h
  · rw [and_iff_right h]
    omega
  · simp [h]

theorem seventeen_forced (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hs : n ≤ 17 ∨ R ≤ 9 ∨ 3*R ≤ n+5) (hl : 5*R+3 ≤ 4*n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε :=
  block_force_of_gap hp hp.two_le hr (fun _ hu =>
    (seventeen_gap_iff hp hn hr (by omega) (by omega) hp.pos).mpr ⟨⟨dvd_rfl,hu⟩,hl⟩)

end TongWorld.ArithmeticCuts
