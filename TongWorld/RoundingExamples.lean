import TongWorld.AlignedGap
import TongWorld.SharpRounding

/-! # Two numerical tests of the exact denominator -/

namespace TongWorld.ArithmeticCuts

theorem two_labels_gap :
    let ε := Real.sqrt (1/2) / 2
    let T := supportTensor (diagonalWords (Fin 2))
    identityMinimum 2 2 1 ε false = 2 ∧
      identityMinimum 2 2 1 ε true = 3 ∧
      tensorMinimum T (CPBound 1) 2 ε false = 3 ∧
      tensorMinimum T (EveryCut 1) 2 ε false = 3 := by
  simpa only [Nat.reduceAdd,Nat.cast_one,Nat.cast_ofNat] using
    aligned_denominator_gap (s := 1) (R := 1) (m := 2) (u := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)

theorem split_255 :
    let ε := Real.sqrt (1/3) / (749 / Real.sqrt 2)
    let T := supportTensor (diagonalWords (Fin 3))
    (∀ restrict : Bool, tensorMinimum T (CPBound 2) 255 ε restrict = 749 ∧
      tensorMinimum T (EveryCut 2) 255 ε restrict = 749) ∧
      roundedBudget 255 1 3 ε false = 764 := by
  let ε := Real.sqrt (1/3) / (749 / Real.sqrt 2)
  let T := supportTensor (diagonalWords (Fin 3))
  have hmin (r : Bool) :
      tensorMinimum T (CPBound 2) 255 ε r = 749 ∧
      tensorMinimum T (EveryCut 2) 255 ε r = 749 ∧
      749 < roundedBudget 255 1 3 ε false := by
    simpa only [splitDen,splitMod,splitTolerance,Nat.reduceMul,Nat.reduceAdd,
      Nat.reduceSub,Nat.cast_ofNat] using split_example 0 r
  refine ⟨fun r => ⟨(hmin r).1,(hmin r).2.1⟩,le_antisymm ?_ ?_⟩
  · unfold roundedBudget
    apply Nat.sInf_le
    refine ⟨by decide,?_,Or.inr (Or.inl (by decide))⟩
    have hE : ε^2 * 3 = 2 / (749:ℝ)^2 := by
      simpa only [splitTolerance,Nat.cast_ofNat] using
        (split_tolerance_scale (d := 749) (by decide)).2.2
    change ((1:ℕ):ℝ)/((764:ℕ):ℝ)^2 ≤ ε^2*((3:ℕ):ℝ)
    rw [Nat.cast_one,Nat.cast_ofNat,Nat.cast_ofNat,hE]
    norm_num
  · change 764 ≤ roundedBudget 255 1 3 ε false
    have hlow := (hmin false).2.2
    have he : 0 < ε := by unfold ε; positivity
    have hres := (roundedBudget_spec (m := 255) (s := 1) (N := 3)
      (by decide) (by decide) (by decide) he false).2.2
    simp only [Nat.cast_ofNat,Bool.false_eq_true,false_and,or_false] at hres
    rcases hres with ⟨k,hk⟩|⟨k,hk⟩ <;> omega

end TongWorld.ArithmeticCuts
