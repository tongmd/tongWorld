import TongWorld.TriGrid
import TongWorld.KoszulGrowth
import TongWorld.SeedPrime
import TongWorld.HighUpper

/-! # Sharp denominator exponents at order eight with five products -/

namespace TongWorld.ArithmeticCuts
open TriCut

/-- At five products on the eight-cycle, odd grids pay at least the
seventh power of the error for every even correction modulus. -/
theorem tri_eight_lower :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 2 ∣ m → ¬ 2 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 8 => i+j) m 5 d ε →
      1 ≤ (d:ℝ)^5 * (B*ε)^7 := by
  obtain ⟨C,hC,hc⟩ := uniform_bound 8 2
  apply koszul_transfer (K:=14*C) Nat.prime_two (by decide : 8 = 2^3) (by positivity)
  intro d δ hd hu hδ A H F a b c ha hf he ht
  rw [mul_assoc]
  refine eight_grid (A:=A) (H:=H) (F:=F) hd hδ.le hC hc ⟨a,b,c,ha⟩ ⟨hf,he⟩ ?_
  have hd' : (d:ZMod 2) ≠ 0 := mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hu
  have hd1 : (d:ZMod 2) = 1 := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hd'
  intro i j k
  have ht' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (ht i j k)
  simp only [TriCut.reduce,hf,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ht',topSum,
    apply_ite Int.cast,Int.cast_one,Int.cast_zero,hd1,one_mul,add_sub_cancel]
  exact if_congr (by omega) rfl rfl

/-- Modulo two the exact exponents are 7/5 when the class forces
the denominator to be odd, and 1 in every other progression. -/
theorem tri_eight_classes {M : ℕ} (hM : 0 < M) (r : ℕ) :
    ClassGrowth 8 2 5 M r (if 2 ∣ M ∧ ¬ 2 ∣ r then 7 else 5) := by
  have hn : 8 = 2^3 := by decide
  split_ifs with h
  · obtain ⟨C,hC,hc⟩ := tri_eight_lower
    exact koszul_class_of_bounds (by decide) dvd_rfl hM h.1 h.2 (by decide)
      ⟨C,hC,hc⟩ (high_upper Nat.prime_two hn (by decide) (by decide)
        (by decide) (by decide) hM r)
  · exact seed_char_growth Nat.prime_two hn (by decide) (by decide) hM h

end TongWorld.ArithmeticCuts
