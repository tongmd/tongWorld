import TongWorld.SeventeenSplit
import TongWorld.KeyNineteen
import TongWorld.DuoTenGrowth
import TongWorld.NineteenFinalBank

/-! # Progression exponents through rank ten and through order nineteen -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
variable {p n e R M r : ℕ} [NeZero n]

theorem nineteen_middle_classes (hr : 10 ≤ R) (hR : R ≤ 14)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth 19 19 R M r (if 19 ∣ M ∧ ¬ 19 ∣ r then splitLevel 19 R else max R (19-R)) := by
  have hp : Nat.Prime 19 := by decide
  have hn := (pow_one 19).symm
  split_ifs with h
  case neg => exact seed_char_growth hp hn (by omega) (by omega) hM h
  refine koszul_class_of_bounds hp.two_le dvd_rfl hM h.1 h.2 (by omega) ?_
    (split_level_upper hp hn (by omega) (by omega) hM r)
  by_cases he : R ≤ 11
  · rw [show splitLevel 19 R = 18 by unfold splitLevel; omega]
    obtain ⟨B,hB,hb⟩ := nineteen_eleven_lower he
    exact ⟨B,hB,hb⟩
  by_cases hh : R = 12
  · rw [show splitLevel 19 R = 17 by unfold splitLevel; omega]
    obtain ⟨B,hB,hb⟩ := nineteen_twelve_lower hh.le
    exact ⟨B,hB,hb⟩
  rw [show splitLevel 19 R = 16 by unfold splitLevel; omega]
  obtain ⟨B,hB,hb⟩ := nineteen_fourteen_lower hR
  exact ⟨B,hB,hb⟩

omit [NeZero n] in
private theorem missing_orders (hp : p.Prime) (hn : n = p^e) (hl : 18 ≤ n) (hu : n < 22) :
    n = 19 := by
  have h18 : n ≠ 18 := by
    intro he
    exact no_mixed_order hp hn Nat.prime_three (by decide)
      (by rw [he]; decide) (by rw [he]; decide)
  have h20 : n ≠ 20 := by
    intro he
    exact no_mixed_order hp hn (by decide : Nat.Prime 5) (by decide)
      (by rw [he]; decide) (by rw [he]; decide)
  have h21 : n ≠ 21 := by
    intro he
    have h3 : 3 ∣ p^e := by rw [← hn,he]; decide
    have h7 : 7 ∣ p^e := by rw [← hn,he]; decide
    have p7 : Nat.Prime 7 := by decide
    have hx := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h3)
    have hy := (Nat.prime_dvd_prime_iff_eq p7 hp).mp (p7.dvd_of_dvd_pow h7)
    omega
  omega

theorem nineteen_split (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 19 ∨ R ≤ 10 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  by_cases old : n ≤ 17 ∨ R ≤ 9 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2
  · exact seventeen_split hp hn hr hR old hM r
  by_cases hg : 22 ≤ n
  · exact ten_window_split hp hn hr (by omega) (by omega) hM r
  have he := missing_orders hp hn (by omega) (by omega)
  have h₁₉ : Nat.Prime 19 := by decide
  have hd : 19 ∣ p^e := by rw [← hn,he]
  have he' := (Nat.prime_dvd_prime_iff_eq h₁₉ hp).mp (h₁₉.dvd_of_dvd_pow hd)
  subst p
  obtain rfl := he
  exact nineteen_middle_classes (by omega) (by omega) hM r

theorem nineteen_all_classes (hr : 0 < R) (hR : R < 19) (hM : 0 < M) (r : ℕ) :
    ClassGrowth 19 19 R M r (if 19 ∣ M ∧ ¬ 19 ∣ r then splitLevel 19 R else max R (19-R)) :=
  nineteen_split (by decide) (pow_one 19).symm hr hR (.inl le_rfl) hM r

theorem nineteen_gap_iff (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 19 ∨ R ≤ 10 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2) (hM : 0 < M) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
      (p ∣ M ∧ ¬ p ∣ r) ∧ 5*R+3 ≤ 4*n := by
  rw [class_diverges_iff hp hn hr hR (nineteen_split hp hn hr hR hs hM r)]
  unfold splitLevel
  split_ifs with h
  · rw [and_iff_right h]
    omega
  · simp [h]

theorem nineteen_forced (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hs : n ≤ 19 ∨ R ≤ 10 ∨ 3*R ≤ n+5) (hl : 5*R+3 ≤ 4*n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε :=
  block_force_of_gap hp hp.two_le hr (fun _ hu =>
    (nineteen_gap_iff hp hn hr (by omega) (by omega) hp.pos).mpr ⟨⟨dvd_rfl,hu⟩,hl⟩)

end TongWorld.ArithmeticCuts
