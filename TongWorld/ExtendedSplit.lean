import TongWorld.MiddleClasses
import TongWorld.LowUnit
import TongWorld.TriEleven
import TongWorld.PencilSplit

/-! # Progressions through order eleven and the exact divergence test -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {p n e R M r : ℕ} [NeZero n]

theorem extended_split (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 11 ∨ R ≤ 6 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  by_cases old : n ≤ 9 ∨ R ≤ 4 ∨ 3*R ≤ n+2 ∨ 4*n ≤ 5*R+2
  · exact pencil_split hp hn hr hR old hM r
  split_ifs with h
  case neg => exact seed_char_growth hp hn hr hR hM h
  by_cases hf : R = 5
  · rw [show splitLevel n R = n by unfold splitLevel; omega]
    exact small_rank_growth hp hn (by omega) hf.le (by omega) hp.two_le dvd_rfl hM h.1 h.2
  by_cases ht : 11 < n
  · have ht' : 13 ≤ n := by
      by_contra! ht'
      have hx : n = 12 := by omega
      exact no_mixed_order hp hn (by decide : Nat.Prime 3) (by decide)
        (by rw [hx]; decide) (by rw [hx]; decide)
    rw [show splitLevel n R = n by unfold splitLevel; omega]
    exact middle_growth hp hn (by omega) (by omega) (by omega) hp.two_le dvd_rfl hM h.1 h.2
  have he : n = 11 := by
    have ht : n ≠ 10 := by
      intro he
      exact no_mixed_order hp hn (by decide : Nat.Prime 5) (by decide)
        (by rw [he]; decide) (by rw [he]; decide)
    omega
  have hd : 11 ∣ p^e := by rw [← hn,he]
  have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_eleven hp).mp
    (Nat.prime_eleven.dvd_of_dvd_pow hd)
  subst p
  obtain rfl := he
  rw [show splitLevel 11 R = (if R=8 then 9 else 10) by unfold splitLevel; split_ifs <;> omega]
  simpa only [if_pos h] using eleven_middle_classes (by omega : 6 ≤ R) (by omega) hM r

theorem eleven_all_classes (hr : 0 < R) (hR : R < 11) (hM : 0 < M) (r : ℕ) :
    ClassGrowth 11 11 R M r (if 11 ∣ M ∧ ¬ 11 ∣ r then splitLevel 11 R else max R (11-R)) :=
  extended_split Nat.prime_eleven (pow_one 11).symm hr hR (.inl le_rfl) hM r

/-- The test only needs the exact level on the class in question. -/
theorem class_diverges_iff {s : ℕ} (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hg : ClassGrowth n p R M r s) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
      max R (n-R) < s := by
  obtain ⟨a,b,ha,hb,hD⟩ := hg.1
  obtain ⟨c,d,hc,hd,hU⟩ := (seed_char_growth hp hn hr hR Nat.one_pos
    (show ¬ (p ∣ 1 ∧ ¬ p ∣ 0) from fun h => h.2 (dvd_zero p))).1
  constructor
  · intro h
    by_contra! hle
    have hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
    obtain ⟨ε,⟨he,hu⟩,hx⟩ := (hi.and (h.eventually (eventually_gt_atTop (max 1 (b/c))))).exists
    have hlo := (hU ε he hu).1
    have hhi := (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one he.le hu hle) (by positivity)).trans (hD ε he hu).2
    have hp' := (multi_minimum_spec (ZMod n) hr hp.two_le Nat.one_pos 0 he).1.1
    have hz : b/c < ((multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
        (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ))^R :=
      (lt_of_le_of_lt (le_max_right _ _) hx).trans_le
        (le_self_pow₀ (le_trans (le_max_left _ _) hx.le) hr.ne')
    have hb' := (div_lt_iff₀ hc).mp hz
    apply (not_le_of_gt hb')
    refine le_trans (mul_le_mul_of_nonneg_left hlo (by positivity)) ?_
    rw [← mul_assoc,div_pow,div_mul_cancel₀ _ (by positivity)]
    exact hhi
  · intro hl
    exact block_ratio hr hl ha hd
      (fun ε he hu => ⟨(multi_minimum_spec (ZMod n) hr hp.two_le Nat.one_pos 0 he).1.1,
        (hU ε he hu).2⟩) (fun ε he hu => (hD ε he hu).1)

theorem split_gap_iff (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 11 ∨ R ≤ 6 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2) (hM : 0 < M) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
      (p ∣ M ∧ ¬ p ∣ r) ∧ 5*R+3 ≤ 4*n := by
  rw [class_diverges_iff hp hn hr hR (extended_split hp hn hr hR hs hM r)]
  unfold splitLevel
  split_ifs with h
  · rw [and_iff_right h]
    omega
  · simp [h]

theorem split_forced (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hs : n ≤ 11 ∨ R ≤ 6 ∨ 3*R ≤ n+5) (hl : 5*R+3 ≤ 4*n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε :=
  block_force_of_gap hp hp.two_le hr (fun _ hu =>
    (split_gap_iff hp hn hr (by omega) (by omega) hp.pos).mpr ⟨⟨dvd_rfl,hu⟩,hl⟩)

end TongWorld.ArithmeticCuts
