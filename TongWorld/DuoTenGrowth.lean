import TongWorld.DuoTenCriterion
import TongWorld.DuoGrowth

/-! # Higher rank bounds from ten displacements -/

namespace TongWorld.ArithmeticCuts
variable {n R p e m M r L : ℕ} [NeZero n]

/-- Gain ten above the baseline n−R, capped by n. -/
theorem ten_window_lower (hp : p.Prime) (hn : n=p^e)
    (hL : 0 < L) (hl : L ≤ n) (hk : R+12 ≤ n) (hg : R+L ≤ n+10) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^L := by
  letI : Fact p.Prime := ⟨hp⟩
  have hc : Pencil.DuoCriterion n R (n-L) (ZMod p) := Pencil.ten_criterion _ hk (by omega)
  have ht : Pencil.DuoTest n R (n-(n-L)) (ZMod p) :=
    Pencil.duo_test (by omega : R < n) (by omega) hc
  rw [show n-(n-L)=L by omega] at ht
  exact Pencil.duo_lower hn (by omega) hL ht

/-- In particular, this gives numerator 23 for rank ten at order 23. -/
theorem ten_window_growth (hp : p.Prime) (hn : n=p^e) (hr : 0 < R)
    (hk : R+12 ≤ n) (hR : R ≤ 10)
    (hm : 2 ≤ m) (hd : p ∣ m) (hM : 0 < M) (hL : p ∣ M) (hu : ¬ p ∣ r) :
    ClassGrowth n m R M r n := by
  obtain ⟨C,hC,h⟩ := ten_window_lower (R:=R) hp hn (by omega : 0 < n) le_rfl hk (by omega)
  exact koszul_class_of_bounds hm hd hM hL hu hr ⟨C,hC,h⟩
    (block_class_upper hm hr (by omega) hM r)

theorem ten_window_split (hp : p.Prime) (hn : n=p^e) (hr : 0 < R)
    (hk : R+12 ≤ n) (hR : R ≤ 10) (hM : 0 < M) (r : ℕ) :
    ClassGrowth n p R M r (if p ∣ M ∧ ¬ p ∣ r then splitLevel n R else max R (n-R)) := by
  split_ifs with h
  · rw [show splitLevel n R = n by unfold splitLevel; omega]
    exact ten_window_growth hp hn hr hk hR hp.two_le dvd_rfl hM h.1 h.2
  exact seed_char_growth hp hn hr (by omega) hM h

end TongWorld.ArithmeticCuts
