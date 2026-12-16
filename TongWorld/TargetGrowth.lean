import TongWorld.MiddleGrowth

/-! # A lower numerator without the half-rank restriction -/

namespace TongWorld.ArithmeticCuts

variable {n p t R : ℕ} [NeZero n]

def targetLevel (n R : ℕ) : ℕ := min (2*(n-R)) (middleLevel n R)

theorem target_lower (hp : p.Prime) (hn : n=p^t) (hn' : 3 ≤ n) (hr : R < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^(targetLevel n R) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hl : 0 < targetLevel n R := by unfold targetLevel middleLevel; omega
  have h : Pencil.ParamTest n R (n-(n-targetLevel n R)) (ZMod p) :=
    Pencil.param_test_extended (ZMod p) hr
      (by unfold targetLevel middleLevel; omega) (by unfold targetLevel middleLevel; omega)
  rw [show n-(n-targetLevel n R) = targetLevel n R by unfold targetLevel middleLevel; omega] at h
  exact Pencil.param_lower hn hn' hl h

end TongWorld.ArithmeticCuts
