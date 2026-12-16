import TongWorld.ElevenMarks
import TongWorld.TriThreshold
import TongWorld.KoszulGrowth
import TongWorld.SeedPrime
import TongWorld.HighUpper

/-! # Sharp unit exponents for six through eight products on eleven labels -/

namespace TongWorld.ArithmeticCuts
open TriCut

variable {R L : ℕ}

local instance : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

private theorem eleven_lower {r s : ℕ} (hs : 0 < s) (hR : R ≤ r)
    (detect : ∀ {U V : Table 11 (ZMod 11)}, Splits U V →
      (flat U).rank ≤ r → (flat V).rank ≤ s-1 →
      (flat (turn U)).rank ≤ r → (flat (turn V)).rank ≤ s-1 →
      (flat (turn (turn U))).rank ≤ r → (flat (turn (turn V))).rank ≤ s-1 →
      ElevenMinor (r+1) U ∨ ElevenMinor s V) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 11 ∣ m → ¬ 11 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 11 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^s := by
  obtain ⟨C,hC,hc⟩ := uniform_bound 11 11
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  apply koszul_transfer (K:=((2*s:ℕ):ℝ)*C) Nat.prime_eleven (pow_one 11).symm (by positivity)
  intro d δ hd hu hδ A H F a b c ha hf he ht
  rw [mul_assoc]
  exact tri_threshold (A:=A) (H:=H) (F:=F) (by decide) hs hR
    (fun h h₁ h₂ h₃ h₄ h₅ h₆ => detect h h₁ h₂ h₃ h₄ h₅ h₆)
    hd hu hδ.le hC hc ⟨a,b,c,ha⟩ ⟨hf,he⟩ ht

/-- The tenth power of the error is forced for every rank up to seven. -/
theorem eleven_seven_lower (hR : R ≤ 7) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 11 ∣ m → ¬ 11 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 11 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^10 :=
  eleven_lower (by decide) hR eleven_seven_detect

/-- The ninth power is forced up to rank eight. -/
theorem eleven_eight_lower (hR : R ≤ 8) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, 11 ∣ m → ¬ 11 ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod 11 => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^9 :=
  eleven_lower (by decide) hR eleven_eight_detect

/-- The unit exponents at ranks six, seven and eight are 5/3, 10/7
and 9/8. The other progressions attain the spacing bound. -/
theorem eleven_middle_classes (hr : 6 ≤ R) (hR : R ≤ 8) (hL : 0 < L) (a : ℕ) :
    ClassGrowth 11 11 R L a (if 11 ∣ L ∧ ¬ 11 ∣ a then (if R=8 then 9 else 10) else R) := by
  have hp := Nat.prime_eleven
  have hn : 11 = 11^1 := (pow_one 11).symm
  split_ifs with h ht
  · obtain ⟨C,hC,hc⟩ := eleven_eight_lower hR
    exact koszul_class_of_bounds hp.two_le dvd_rfl hL h.1 h.2 (by omega)
      ⟨C,hC,hc⟩ (high_upper hp hn (by omega) (by omega) (by decide) (by omega) hL a)
  · obtain ⟨C,hC,hc⟩ := eleven_seven_lower (by omega : R ≤ 7)
    exact koszul_class_of_bounds hp.two_le dvd_rfl hL h.1 h.2 (by omega)
      ⟨C,hC,hc⟩ (high_upper hp hn (by omega) (by omega) (by decide) (by omega) hL a)
  · have hmax : max R (11-R) = R := by omega
    simpa only [hmax] using seed_char_growth hp hn (by omega : 0 < R) (by omega) hL h

end TongWorld.ArithmeticCuts
