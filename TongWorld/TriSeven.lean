import TongWorld.SevenGrid
import TongWorld.KoszulGrowth
import TongWorld.SeedPrime
import TongWorld.HighUpper

/-! # Sharp unit exponents on seven labels at four and five products -/

namespace TongWorld.ArithmeticCuts
open TriCut

variable {R M : ℕ}

/-- Every correction modulus divisible by seven has this obstruction
on the seven-cycle when the denominator is prime to seven. -/
theorem tri_seven_lower (hR : R ≤ 5) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 7 ∣ m → ¬ 7 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 7 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^6 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨C,hC,hc⟩ := uniform_bound 7 7
  apply koszul_transfer (K:=12*C) (by decide : Nat.Prime 7) (pow_one 7).symm (by positivity)
  intro d δ hd hu hδ A H F a b c ha hf he ht
  rw [mul_assoc]
  exact seven_grid (A:=A) (H:=H) (F:=F) hR hd hu hδ.le hC hc ⟨a,b,c,ha⟩ ⟨hf,he⟩ ht

/-- With four or five products the unit exponent is 6/R.
All other progressions retain the spacing exponent. -/
theorem tri_seven_classes (hr : 4 ≤ R) (hR : R ≤ 5) (hM : 0 < M) (r : ℕ) :
    ClassGrowth 7 7 R M r (if 7 ∣ M ∧ ¬ 7 ∣ r then 6 else R) := by
  have hp : Nat.Prime 7 := by decide
  split_ifs with h
  · obtain ⟨C,hC,hc⟩ := tri_seven_lower hR
    exact koszul_class_of_bounds hp.two_le dvd_rfl hM h.1 h.2 (by omega)
      ⟨C,hC,hc⟩ (high_upper hp (pow_one 7).symm (by omega) (by omega)
        (by decide) (by omega) hM r)
  · have hmax : max R (7-R) = R := by omega
    simpa only [hmax] using seed_char_growth hp (pow_one 7).symm (by omega : 0 < R) (by omega) hM h

end TongWorld.ArithmeticCuts
