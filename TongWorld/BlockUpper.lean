import TongWorld.ResidueGrowth
import TongWorld.ResidueUpper
import TongWorld.BlockLower

/-! # Bounds in arbitrary progressions without a local compatibility test -/

namespace TongWorld.ArithmeticCuts
open Polynomial
variable {n m M R p e r : ℕ} [NeZero n]

/-- The full period polynomial absorbs the whole constant in the splitting. -/
theorem block_full_cover (hm : 2 ≤ m) (R : ℕ) : SplitCover n m n R 1 := by
  letI : Fact (1 < m*1) := ⟨by omega⟩
  refine ⟨X^n-1,X^R,1,?_,?_,monic_X_pow _,natDegree_X_pow _,?_,?_⟩
  · simpa using monic_X_pow_sub_C (1 : ZMod (m*1)) (NeZero.ne n)
  · simpa using natDegree_X_pow_sub_C (n:=n) (r:=(1:ZMod (m*1)))
  · exact dvd_mul_right _ _
  · simp

/-- Every cyclic table has a class upper bound with error power n. -/
theorem block_class_upper (hm : 2 ≤ m) (hr : 0 < R) (hR : R < n) (hM : 0 < M) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (multiMinimum (fun i j : ZMod n => i+j) m R M r ε:ℝ)^R * ε^n ≤ B := by
  have h := residue_upper (show 2 ≤ m*1 by omega) hr hR.le hM Nat.one_pos
    (Nat.coprime_one_right _) (Nat.coprime_one_left _) (fun _ => block_full_cover hm R)
    (fun h => (lt_irrefl _ h).elim)
  rw [mul_one m] at h
  obtain ⟨C,B,hB,hu⟩ := h
  refine class_growth_upper hr hM ⟨C,B,hB,fun t ht => ?_⟩
  obtain ⟨D,hD,hf,hg⟩ := hu t ht
  exact ⟨D,hD,hf,by rw [hg,Nat.gcd_one_left]; exact one_dvd _⟩

/-- A two-sided estimate, with different powers in general. -/
theorem block_class_interval (hp : p.Prime) (hn : n = p^e) (hm : p ∣ m)
    (hm' : 2 ≤ m) (hM : 0 < M) (hPM : p ∣ M) (hu : ¬ p ∣ r)
    (hr : 0 < R) (hR : R < n) :
    let D := multiMinimum (fun i j : ZMod n => i+j) m R M r
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      1/(n:ℝ)^unitLevel n R ≤ (D ε:ℝ)^R * ε^unitLevel n R ∧
      (D ε:ℝ)^R * ε^n ≤ B := by
  obtain ⟨B,hB,h⟩ := block_class_upper hm' hr hR hM r
  exact ⟨B,hB,fun ε he hε =>
    ⟨block_class_bound hp hn hm hm' hM hPM hu hr hR he,h ε he hε⟩⟩

end TongWorld.ArithmeticCuts
