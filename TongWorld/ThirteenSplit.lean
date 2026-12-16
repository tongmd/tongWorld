import TongWorld.TriThirteen
import TongWorld.ExtendedSplit

/-! # All ranks through thirteen labels and all periods through rank seven -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {p n e R M r : ℕ} [NeZero n]

omit [NeZero n] in
private theorem no_fifteen (hp : p.Prime) (hn : n = p^e) (h : n = 15) : False := by
  have aux (q : ℕ) (hq : q.Prime) (hd : q ∣ 15) : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (by rw [← hn,h]; exact hd))
  have := aux 3 Nat.prime_three (by decide)
  have := aux 5 (by decide) (by decide)
  omega

theorem thirteen_split (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 13 ∨ R ≤ 7 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2)
    (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  by_cases old : n ≤ 11 ∨ R ≤ 6 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2
  · exact extended_split hp hn hr hR old hM r
  have he : n = 13 := by
    have ht : n ≠ 12 := by
      intro h
      exact no_mixed_order hp hn (by decide : Nat.Prime 3) (by decide)
        (by rw [h]; decide) (by rw [h]; decide)
    have ht' : n ≠ 14 := by
      intro h
      exact no_mixed_order hp hn (by decide : Nat.Prime 7) (by decide)
        (by rw [h]; decide) (by rw [h]; decide)
    have hf : n ≠ 15 := no_fifteen hp hn
    omega
  have hd : 13 ∣ p^e := by rw [← hn,he]
  have hq : Nat.Prime 13 := by decide
  have he' := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  subst p
  obtain rfl := he
  rw [show splitLevel 13 R = (if R=9 then 11 else 12) by unfold splitLevel; split_ifs <;> omega,
    show max R (13-R) = R by omega]
  exact thirteen_middle_classes (by omega) (by omega) hM r

theorem thirteen_gap_iff (hp : p.Prime) (hn : n = p^e) (hr : 0 < R) (hR : R < n)
    (hs : n ≤ 13 ∨ R ≤ 7 ∨ 3*R ≤ n+5 ∨ 4*n ≤ 5*R+2) (hM : 0 < M) :
    Tendsto (fun ε : ℝ => (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ) /
      (multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε:ℝ)) (𝓝[>] 0) atTop ↔
      (p ∣ M ∧ ¬ p ∣ r) ∧ 5*R+3 ≤ 4*n := by
  rw [class_diverges_iff hp hn hr hR (thirteen_split hp hn hr hR hs hM r)]
  unfold splitLevel
  split_ifs with h
  · rw [and_iff_right h]
    omega
  · simp [h]

theorem thirteen_forced (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hs : n ≤ 13 ∨ R ≤ 7 ∨ 3*R ≤ n+5) (hl : 5*R+3 ≤ 4*n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∣ multiMinimum (fun i j : ZMod n => i+j) p R 1 0 ε :=
  block_force_of_gap hp hp.two_le hr (fun _ hu =>
    (thirteen_gap_iff hp hn hr (by omega) (by omega) hp.pos).mpr ⟨⟨dvd_rfl,hu⟩,hl⟩)

end TongWorld.ArithmeticCuts
