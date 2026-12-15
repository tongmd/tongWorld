import TongWorld.FourGrid
import TongWorld.TriEight
import TongWorld.KoszulGrowth
import TongWorld.SeedPrime
import TongWorld.HighClasses

/-! # Sharp denominator exponents at order eight with four products -/

namespace TongWorld.ArithmeticCuts
open TriCut

/-- At four products on the eight-cycle, odd grids pay at least the
eighth power of the error for every even correction modulus. -/
theorem four_eight_lower :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 2 ∣ m → ¬ 2 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 8 => i+j) m 4 d ε →
      1 ≤ (d:ℝ)^4 * (B*ε)^8 := by
  obtain ⟨C,hC,hc⟩ := uniform_bound 8 2
  apply koszul_transfer (K:=16*C) Nat.prime_two (by decide : 8 = 2^3) (by positivity)
  intro d δ hd hu hδ A H F a b c ha hf he ht
  rw [mul_assoc]
  refine four_grid (A:=A) (H:=H) (F:=F) hd hδ.le hC hc ⟨a,b,c,ha⟩ ⟨hf,he⟩ ?_
  have hd' : (d:ZMod 2) ≠ 0 := mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hu
  have hd1 : (d:ZMod 2) = 1 := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hd'
  intro i j k
  have ht' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (ht i j k)
  simp only [TriCut.reduce,hf,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ht',topSum,
    apply_ite Int.cast,Int.cast_one,Int.cast_zero,hd1,one_mul,add_sub_cancel]
  exact if_congr (by omega) rfl rfl

/-- For four products, every odd progression has exponent two for
any even correction modulus. -/
theorem four_eight_growth {m M r : ℕ} (hm : 2 ≤ m) (hd : 2 ∣ m) (hM : 0 < M)
    (hL : 2 ∣ M) (hu : ¬ 2 ∣ r) : ClassGrowth 8 m 4 M r 8 := by
  obtain ⟨C,hC,h⟩ := four_eight_lower
  exact koszul_class_of_bounds hm hd hM hL hu (by decide) ⟨C,hC,h⟩
    (block_class_upper hm (by decide) (by decide) hM r)

/-- Numerator of the exponent at rank R on the eight-cycle modulo two. -/
def eightLevel (R M r : ℕ) : ℕ :=
  if 2 ∣ M ∧ ¬ 2 ∣ r then
    if R ≤ 4 then 8 else if R = 5 then 7 else R
  else max R (8-R)

/-- The complete table on eight cyclic labels at all proper positive
ranks. The period and residue are arbitrary. -/
theorem eight_all_classes {R M : ℕ} (hr : 0 < R) (hR : R < 8)
    (hM : 0 < M) (r : ℕ) : ClassGrowth 8 2 R M r (eightLevel R M r) := by
  have hn : 8 = 2^3 := by decide
  unfold eightLevel
  by_cases h : 2 ∣ M ∧ ¬ 2 ∣ r
  · rw [if_pos h]
    by_cases hs : R ≤ 4
    · rw [if_pos hs]
      by_cases he : R = 4
      · subst R
        exact four_eight_growth (by decide) dvd_rfl hM h.1 h.2
      by_cases hl : R = 1
      · subst R
        simpa only [if_pos h] using high_one Nat.prime_two hn (by decide) hM r
      have h₂ : 2 ≤ R := by omega
      have h₃ : R ≤ 3 := by omega
      exact axes_growth Nat.prime_two hn h₂ (by interval_cases R <;> decide)
        (by decide) dvd_rfl hM h.1 h.2
    rw [if_neg hs]
    split_ifs with he
    · subst R
      simpa only [if_pos h] using tri_eight_classes hM r
    · have hu : unitLevel 8 R = R := by unfold unitLevel; omega
      simpa only [hu] using
        high_matching Nat.prime_two hn hr (by omega) (by omega) hM h.1 h.2
  · rw [if_neg h]
    exact seed_char_growth Nat.prime_two hn hr hR hM h

end TongWorld.ArithmeticCuts
