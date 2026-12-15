import TongWorld.RoundBudget

/-! # Opposite unit residues near the rounding threshold -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- The two factors are consecutive odd numbers. -/
def splitMod (n : ℕ) : ℕ := (2*n+17)*(2*n+15)

/-- Subtract the midpoint of the two factors from three times their product. -/
def splitDen (n : ℕ) : ℕ := 3 * splitMod n - (2*n+16)

private theorem split_den_add (n : ℕ) :
    splitDen n + (2*n+16) = 3 * splitMod n := by
  unfold splitDen
  apply Nat.sub_add_cancel
  unfold splitMod
  nlinarith

/-- The denominator has opposite unit residues at the two factors. Its
energy scale lies strictly above the previous positive unit residue. -/
theorem split_parameters (n : ℕ) :
    let p := 2*n+17
    let q := 2*n+15
    let d := splitDen n
    let m := splitMod n
    2 ≤ m ∧ 0 < d ∧ Nat.Coprime p q ∧ Nat.Coprime p d ∧ Nat.Coprime q d ∧
      p ∣ d-1 ∧ q ∣ d+1 ∧ 2*(m:ℝ)+1 < (d:ℝ) / Real.sqrt 2 ∧ d < 3*m-1 := by
  have ha := split_den_add n
  have hp : splitDen n = (2*n+17)*(6*n+44)+1 := by
    unfold splitMod at ha
    nlinarith only [ha]
  have hq : splitDen n + 1 = (2*n+15)*(6*n+50) := by
    unfold splitMod at ha
    nlinarith only [ha]
  refine ⟨?_,by omega,?_,?_,?_,⟨6*n+44,by omega⟩,⟨6*n+50,hq⟩,?_,by omega⟩
  · unfold splitMod
    nlinarith
  · refine Nat.isCoprime_iff_coprime.mp ⟨-((n:ℤ)+7),(n:ℤ)+8,?_⟩
    push_cast
    ring
  · refine Nat.isCoprime_iff_coprime.mp ⟨-(6*(n:ℤ)+44),1,?_⟩
    rw [hp]
    push_cast
    ring
  · refine Nat.isCoprime_iff_coprime.mp ⟨6*(n:ℤ)+50,-1,?_⟩
    have hq' : (splitDen n:ℤ) + 1 = (2*(n:ℤ)+15)*(6*(n:ℤ)+50) := by exact_mod_cast hq
    push_cast
    linarith only [hq']
  · have hs : Real.sqrt 2 < 10/7 := by
      nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
    refine (mul_lt_mul_of_pos_left hs (by positivity)).trans ?_
    rw [hp]
    unfold splitMod
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The normalized scale approaches the sharp constant. -/
theorem split_scale_limit :
    Tendsto (fun n => ((splitDen n:ℝ)/Real.sqrt 2) / splitMod n)
      atTop (𝓝 (3 / Real.sqrt 2)) := by
  have hq : Tendsto (fun n : ℕ => 2*(n:ℝ)+15) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => (2*(n:ℝ)+16) / splitMod n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by unfold splitMod; positivity)
      (fun n => ?_) (tendsto_inv_atTop_zero.comp hq)
    change (2*(n:ℝ)+16) / splitMod n ≤ (2*(n:ℝ)+15)⁻¹
    unfold splitMod
    push_cast
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have ht := ((tendsto_const_nhds (x := (3:ℝ))).sub he).div_const (Real.sqrt 2)
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have ha : (splitDen n:ℝ) + (2*(n:ℝ)+16) = 3 * splitMod n := by
    exact_mod_cast split_den_add n
  have hm : (0:ℝ) < splitMod n := by unfold splitMod; positivity
  dsimp only
  rw [div_right_comm]
  congr 1
  field_simp
  linarith

end TongWorld.ArithmeticCuts
