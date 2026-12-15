import TongWorld.NineGrid
import TongWorld.KoszulGrowth
import TongWorld.SeedPrime
import TongWorld.HighUpper

/-! # Sharp unit exponents on nine labels at five and six products -/

namespace TongWorld.ArithmeticCuts
open TriCut

variable {R M : ℕ}

/-- Divisibility of the correction modulus by three suffices for the
lower bound on unit denominators of the nine-cycle. -/
theorem tri_nine_lower (hR : R ≤ 6) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 3 ∣ m → ¬ 3 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 9 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^8 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨C,hC,hc⟩ := uniform_bound 9 3
  apply koszul_transfer (K:=16*C) (by decide : Nat.Prime 3) (by decide : 9 = 3^2) (by positivity)
  intro d δ hd hu hδ A H F a b c ha hf he ht
  rw [mul_assoc]
  exact nine_grid (A:=A) (H:=H) (F:=F) hR hd hu hδ.le hC hc ⟨a,b,c,ha⟩ ⟨hf,he⟩ ht

/-- The unit exponents are 8/5 and 4/3. Every progression that admits
multiples of three retains the spacing exponent. -/
theorem tri_nine_classes (hr : 5 ≤ R) (hR : R ≤ 6) (hM : 0 < M) (r : ℕ) :
    ClassGrowth 9 3 R M r (if 3 ∣ M ∧ ¬ 3 ∣ r then 8 else R) := by
  have hp : Nat.Prime 3 := by decide
  have hn : 9 = 3^2 := by decide
  split_ifs with h
  · obtain ⟨C,hC,hc⟩ := tri_nine_lower hR
    exact koszul_class_of_bounds hp.two_le dvd_rfl hM h.1 h.2 (by omega)
      ⟨C,hC,hc⟩ (high_upper hp hn (by omega) (by omega)
        (by decide) (by omega) hM r)
  · have hmax : max R (9-R) = R := by omega
    simpa only [hmax] using seed_char_growth hp hn (by omega : 0 < R) (by omega) hM h

end TongWorld.ArithmeticCuts
