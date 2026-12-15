import TongWorld.DiagonalThree
import TongWorld.ThreePrecision
import TongWorld.TripleRounding

/-! # A denominator gap at a common prime modulus and rank budget -/

namespace TongWorld.ArithmeticCuts

/-- At tolerance 1/√6, the three-by-three identity admits denominator two.
A third copy of the same labels raises the minimum to three, even when
coprimality is required of both denominators. -/
theorem three_contrast (P : (Entries (fun _ : Fin 3 => Fin 3) → ℝ) → Prop)
    (hp : ∀ Z, CPBound 2 Z → P Z) (hz : ∀ Z, P Z → EveryCut 2 Z) (restrict : Bool) :
    let ε := 1 / Real.sqrt 6
    identityMinimum 3 5 2 ε restrict = 2 ∧
      tensorMinimum (supportTensor (diagonalWords (Fin 3))) P 5 ε restrict = 3 := by
  let ε := 1 / Real.sqrt 6
  have he : 0 < ε := by unfold ε; positivity
  have heq : ε^2 * 3 = 1/2 := by
    unfold ε
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlo {d : ℕ} (hf : CutFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) 5 2 d ε) :
      2 ≤ d := by
    have hd := hf.1
    by_contra! hlt
    have h1 : d = 1 := by omega
    have h := (three_five_iff hd).mp hf
    norm_num [h1,heq] at h
  constructor
  · change identityMinimum 3 5 2 ε restrict = 2
    apply le_antisymm
    · unfold identityMinimum cutMinimum
      apply Nat.sInf_le
      refine ⟨(three_five_iff (by decide : 0 < 2)).mpr (Or.inr ?_),fun _ => by decide⟩
      norm_num [heq]
    · exact hlo (identity_minimum_spec (N := 3) (R := 2) (K := 1) (m := 5)
        (by decide) (by decide) (by decide) he restrict).1.1
  · let e := diagonalWords (Fin 3)
    have hn : Fintype.card (Fin 3) = 1+2 := by decide
    obtain ⟨hc,hi,hj,hk⟩ := diagonal_three_blocks (Fin 3)
    change tensorMinimum (supportTensor e) P 5 ε restrict = 3
    apply tensor_offset_minimum e hn (by decide) (by decide) P hp (by decide)
      (by decide) (by decide) _ _ restrict
    · norm_num [heq]
    intro d hlt hf
    have hd2 := hlo (tensor_identity_lower e (· = 0) hc P (fun Z h => hz Z h _)
      hn (by decide) hf)
    have h2 : d = 2 := by omega
    subst d
    obtain ⟨hd,B,G,Z,E,hP,ha,h,hE⟩ := hf
    have hgap := (three_cut_gap e (· = 0) (· = 1) (· = 2) hc hi hj hk hn
      (by decide : 2 ≤ 5) hd lcm_five_two B G Z E
      (hz Z hP _) (hz Z hP _) (hz Z hP _) ha h).2 (by decide)
    norm_num [support_energy,heq] at hE
    norm_num at hgap
    linarith only [hgap,hE]

end TongWorld.ArithmeticCuts
