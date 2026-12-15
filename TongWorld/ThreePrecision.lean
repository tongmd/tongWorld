import TongWorld.ThreeLevels
import TongWorld.SevenWitness
import TongWorld.SmallQuadratic
import TongWorld.TripleBudget

/-! # A second rounding rule for the three-by-three identity, rank two -/

noncomputable section
namespace TongWorld.ArithmeticCuts
variable {m d : ℕ} {ε : ℝ}

/-- Small composite factors are allowed in the same test. The extra
coprimality requirement, when present, is imposed only after the test. -/
def quadraticBudget (m : ℕ) (ε : ℝ) (restrict : Bool) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ (restrict = true → Nat.Coprime d m) ∧
    ((1 ≤ (d:ℝ)^2 * (ε^2 * 3) ∧ linearResidueTest m d) ∨
     (2 ≤ (d:ℝ)^2 * (ε^2 * 3) ∧ quadraticResidueTest m d))}

private theorem three_budget_member (hm : 2 ≤ m) (he : 0 < ε) (r : Bool) :
    let a := roundedBudget m 1 3 ε (!r)
    0 < a ∧ (r = true → Nat.Coprime a m) ∧
      (1 ≤ (a:ℝ)^2 * (ε^2 * 3) ∧ linearResidueTest m a) := by
  obtain ⟨hd,hE,hres⟩ := roundedBudget_spec hm (by decide : 0 < 1) (by decide : 0 < 3) he (!r)
  rw [Nat.cast_one,Nat.cast_ofNat,div_le_iff₀ (by positivity),mul_comm (ε^2 * 3)] at hE
  refine ⟨hd,?_,hE,?_⟩
  · intro h
    apply signed_coprime
    simpa [h] using hres
  · rcases hres with h|h|⟨_,h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    exact Or.inl h

theorem three_precision (hm : 2 ≤ m) (he : 0 < ε) (r : Bool)
    (hu : (2*(m:ℝ)-2)/Real.sqrt 3 < Real.sqrt (1/3)/ε ∨ m = 5) :
    identityMinimum 3 m 2 ε r = quadraticBudget m ε r := by
  let B := {d : ℕ | 0 < d ∧ (r = true → Nat.Coprime d m) ∧
    ((1 ≤ (d:ℝ)^2 * (ε^2 * 3) ∧ linearResidueTest m d) ∨
     (2 ≤ (d:ℝ)^2 * (ε^2 * 3) ∧ quadraticResidueTest m d))}
  let b := roundedBudget m 1 3 ε (!r)
  have hw : b ∈ B := by
    obtain ⟨hd,hc,h⟩ := three_budget_member hm he r
    exact ⟨hd,hc,Or.inl h⟩
  let D := identityMinimum 3 m 2 ε r
  change D = sInf B
  apply le_antisymm
  · obtain ⟨hd,hc,ht⟩ := Nat.sInf_mem (show B.Nonempty from ⟨b,hw⟩)
    unfold D identityMinimum cutMinimum
    apply Nat.sInf_le
    refine ⟨?_,hc⟩
    rcases ht with ⟨h1,hl⟩|⟨h2,hq⟩
    · exact three_linear hm hd h1 hl
    exact three_quadratic hd h2 hq
  · by_cases h : b ≤ D
    · exact (Nat.sInf_le hw).trans h
    have hlt : D < b := lt_of_not_ge h
    obtain ⟨hf,hc⟩ := (identity_minimum_spec (N := 3) (R := 2) (K := 1)
      (by decide) (by decide) hm he r).1
    apply Nat.sInf_le
    refine ⟨hf.1,hc,?_⟩
    rcases hu with hu|rfl
    · have hscale : (2*(m:ℝ)-2)/Real.sqrt 3 < Real.sqrt (((1:ℕ):ℝ)/((3:ℕ):ℝ))/ε :=
        by simpa only [Nat.cast_one,Nat.cast_ofNat] using hu
      have h3 := below_rounded_triple hm (by decide : 0 < 1) (by decide : 0 < 3) he hscale hlt
      rw [Nat.cast_one,Nat.cast_ofNat,mul_one] at h3
      exact (three_below_three hm hf.1 h3).mp hf
    · obtain ⟨h1,h2,_⟩ := three_thresholds hm hf
      by_cases hl : linearResidueTest 5 D
      · exact Or.inl ⟨h1,hl⟩
      exact Or.inr ⟨h2 hl,five_quadratic D⟩

/-- The criterion for each fixed denominator holds at every tolerance. -/
theorem three_five_iff (hd : 0 < d) :
    CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) 5 2 d ε ↔
      (1 ≤ (d:ℝ)^2 * (ε^2*3) ∧ linearResidueTest 5 d) ∨ 2 ≤ (d:ℝ)^2 * (ε^2*3) := by
  have hm : 2 ≤ 5 := by decide
  constructor
  · intro hf
    obtain ⟨h1,h2,_⟩ := three_thresholds hm hf
    by_cases hl : linearResidueTest 5 d
    · exact Or.inl ⟨h1,hl⟩
    exact Or.inr (h2 hl)
  rintro (⟨h1,hl⟩|h2)
  · exact three_linear hm hd h1 hl
  exact three_quadratic hd h2 (five_quadratic d)

theorem three_seven_iff (hd : 0 < d) :
    CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) 7 2 d ε ↔
      (1 ≤ (d:ℝ)^2 * (ε^2*3) ∧ linearResidueTest 7 d) ∨ 3 ≤ (d:ℝ)^2 * (ε^2*3) := by
  have hm : 2 ≤ 7 := by decide
  constructor
  · intro hf
    obtain ⟨h1,_,h3⟩ := three_thresholds hm hf
    by_cases hl : linearResidueTest 7 d
    · exact Or.inl ⟨h1,hl⟩
    exact Or.inr (h3 (fun hq => hl ((seven_quadratic_iff d).mp hq)))
  rintro (⟨h1,hl⟩|h3)
  · exact three_linear hm hd h1 hl
  by_cases hl : linearResidueTest 7 d
  · exact three_linear hm hd (le_trans (by norm_num) h3) hl
  obtain ⟨F,K,hF,h⟩ := seven_witness hd hl
  apply (three_grid hd).mpr
  refine ⟨F,K,?_,h⟩
  have he := congrArg (Int.cast : ℤ → ℝ) hF
  push_cast at he
  exact he.trans_le h3

end TongWorld.ArithmeticCuts
end
