import TongWorld.SevenFactors
import TongWorld.SevenGlue
import TongWorld.SevenScale

/-! # Two products on seven labels with a quintic denominator -/

namespace TongWorld.ArithmeticCuts

private def sevenNum (c K : ℤ) (s v : ℕ → ℤ) (i : Fin 4) (k : ℕ) : ℤ :=
  ![-s (k+1) - v k,
    K*(s k - 2*s (k+1) + (c+1)*v k),
    K^2*(2*s k - s (k+1) - (c+1)*v k),
    K^3*(s k+v k)] i

private theorem seven_num_eval (c K : ℤ) (s v : ℕ → ℤ) (k : ℕ)
    (t T d₂ d₃ : ℤ) (hT : T = K*t) (h₂ : d₂ = (T+1)^2)
    (h₃ : d₃ = T^3-(c+1)*T^2+(c+1)*T-1) :
    (∑ i : Fin 4, t^i.val * sevenNum c K s v i k) =
      d₂*(T*s k - s (k+1)) + d₃*v k := by
  rw [h₂,h₃,hT,Fin.sum_univ_four]
  simp [sevenNum, show (3:Fin 4).val = 3 from rfl]
  ring

/-- Gluing a cubic and a quadratic grid keeps the error numerator
of degree at most three. The lifted CP budget remains two. -/
theorem seven_two_upper {m : ℕ} (hm : 2 ≤ m) (h7 : ¬ 49 ∣ m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 7 → p%7=1 ∨ p%7=6) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t →
      ∃ d : ℕ, d ≤ C*t^5 ∧ MultiFeasible (fun i j : ZMod 7 => i+j) m 2 d (B/(t:ℝ)^2) := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hpoly⟩ := seven_factors hm h7 hg
  obtain ⟨d₀,s,v,hd,hs,hv,h0⟩ := seven_companion (m := m) a b c
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hpoly
  let K := (2*c+4)*(m*d₀)
  refine ⟨d₀*(K+1)^5,cycle_growth (n := 7) hm (by decide : 0 < 2)
    2 3 (sevenNum c K s v) _ ?_⟩
  intro t ht
  let T := K*t
  let d₂ := (T+1)^2
  obtain ⟨d₃,h₃,hcop,hlo,hhi⟩ := seven_scale hc hm hd ht
  have hT : m*d₀ ∣ T := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨r,hr⟩ := seven_glue (T := T) (d₂ := d₂) a b c hT hcop h₃ rfl d₀ s v hs hv h0
  refine ⟨d₀*d₂*d₃,hlo,hhi,r,?_⟩
  have he (k : ℕ) : (∑ i : Fin (3+1), (t:ℤ)^i.val * sevenNum c K s v i k) =
      (d₂:ℤ)*((T:ℤ)*s k - s (k+1)) + (d₃:ℤ)*v k :=
    seven_num_eval c K s v k t T d₂ d₃ (Nat.cast_mul _ _)
      (by unfold d₂; push_cast; rfl) h₃
  dsimp only
  simp only [he,← sub_sub,← Nat.mul_assoc]
  exact hr

end TongWorld.ArithmeticCuts
