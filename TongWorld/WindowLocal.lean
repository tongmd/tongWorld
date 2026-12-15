import TongWorld.WindowCut
import TongWorld.FlatCut
import TongWorld.MultiExponent

/-! # A local degree obstruction gives a denominator bound -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- A factor-degree obstruction over a single residue field forces
the denominator lower bound with constant `1 / n^L`. -/
theorem window_cut_lower {n m R L p : ℕ} [NeZero n] (hm : 2 ≤ m) (hr : 0 < R)
    (hl : L ≤ n) (hp : p.Prime) (hd : p ∣ m)
    (ho : ∀ A B : Polynomial (ZMod p), A.Monic → B.Monic → A*B = X^n-1 →
      B.natDegree ≤ R → L ≤ A.natDegree) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      A ≤ (multiMinimum (fun i j : ZMod n => i+j) m R 1 0 ε:ℝ)^R * ε^L := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn := NeZero.pos n
  refine ⟨1/(n:ℝ)^L,by positivity,fun ε he _ => ?_⟩
  have h := flat_cut_lower (windowEmb hl) hp hd hm (window_cut hl ho)
    (multi_minimum_spec (ZMod n) hr hm Nat.one_pos 0 he).1
  rw [ZMod.card,Fintype.card_fin,abs_of_pos he,mul_pow] at h
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

end TongWorld.ArithmeticCuts
