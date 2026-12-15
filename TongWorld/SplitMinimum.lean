import TongWorld.DoubleEnergy
import TongWorld.TensorDiagonal
import TongWorld.TensorVarying

/-! # When the cost of a forbidden residue is attained

For the three-word diagonal the doubled energy is sufficient in the
presence of a suitable common CP witness. No smaller denominator is
possible in the open interval between the signed classes around 2m and 3m.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

def splitTolerance (d : ℕ) : ℝ := Real.sqrt (1/3) / ((d:ℝ) / Real.sqrt 2)

theorem split_tolerance_scale {d : ℕ} (hd : 0 < d) :
    0 < splitTolerance d ∧ Real.sqrt (1/3) / splitTolerance d = d / Real.sqrt 2 ∧
      splitTolerance d ^ 2 * 3 = 2 / (d:ℝ)^2 := by
  unfold splitTolerance
  have hd' : (d:ℝ) ≠ 0 := by positivity
  refine ⟨by positivity,?_,?_⟩
  · field_simp
  · rw [div_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    field_simp
    ring

private theorem exclude_signed {m d a : ℕ} (hm : 2 ≤ m) (hl : 2*m+1 < a)
    (hh : a ≤ d) (hd : d < 3*m-1) :
    ¬ ((m:ℤ) ∣ (a:ℤ)-1 ∨ (m:ℤ) ∣ (a:ℤ)+1) := by
  have aux (b : ℤ) (h : 2*(m:ℤ) < b) (h' : b < 3*(m:ℤ)) (hdv : (m:ℤ) ∣ b) : False := by
    obtain ⟨k,rfl⟩ := hdv
    have hm' : 0 < (m:ℤ) := by omega
    rw [mul_comm (m:ℤ)] at h h'
    have := (mul_lt_mul_iff_of_pos_right hm').mp h
    have := (mul_lt_mul_iff_of_pos_right hm').mp h'
    omega
  rintro (h|h)
  · exact aux _ (by omega) (by omega) h
  · exact aux _ (by omega) (by omega) h

theorem split_minimum {m d : ℕ} (hm : 2 ≤ m) (hd : 0 < d) (hcop : Nat.Coprime d m)
    (hl : 2*(m:ℝ)+1 < (d:ℝ)/Real.sqrt 2) (hh : d < 3*m-1)
    (hf : TensorFeasible (supportTensor (diagonalWords (Fin 3))) (CPBound 2) m d (splitTolerance d))
    (restrict : Bool) :
    let T := supportTensor (diagonalWords (Fin 3))
    tensorMinimum T (CPBound 2) m (splitTolerance d) restrict = d ∧
      tensorMinimum T (EveryCut 2) m (splitTolerance d) restrict = d ∧
      d < roundedBudget m 1 3 (splitTolerance d) false := by
  let e := diagonalWords (Fin 3)
  let T := supportTensor e
  let ε := splitTolerance d
  have hn : Fintype.card (Fin 3) = 1 + 2 := by decide
  have hc := diagonal_separates (Fin 3) 0
  have hi : IndependentBlock e (· = 0) (· = 1) :=
    ⟨diagonal_separates (Fin 3) 1,diagonal_splice _⟩
  obtain ⟨he,hu,hE⟩ := split_tolerance_scale hd
  have hlow : 2*(m:ℝ)+1 < Real.sqrt (1/3) / ε := hl.trans_eq hu.symm
  have aux (P : (Entries (fun _ : Fin 3 => Fin 3) → ℝ) → Prop)
      (hp : ∀ Z, CPBound 2 Z → P Z) (hz : ∀ Z, P Z → EveryCut 2 Z) :
      tensorMinimum T P m ε restrict = d := by
    let S := {a | TensorFeasible T P m a ε ∧ (restrict = true → Nat.Coprime a m)}
    have hw : d ∈ S := by
      obtain ⟨h,B,G,Z,E,hZ,ha,ht,herr⟩ := hf
      exact ⟨⟨h,B,G,Z,E,hp Z hZ,ha,ht,herr⟩,fun _ => hcop⟩
    have hlo : Real.sqrt (1/3) / ε ≤ ((sInf S : ℕ):ℝ) := by
      have h := (tensor_high_rank_bounds e _ hc hn (by decide) (by decide) hm P hp
        (fun Z h => hz Z h _) he restrict).1
      simpa only [Fintype.card_fin,Nat.cast_ofNat,Nat.cast_one] using h
    have hl' : 2*m+1 < sInf S := by exact_mod_cast hlow.trans_le hlo
    change sInf S = d
    refine le_antisymm (Nat.sInf_le hw) (le_of_not_gt ?_)
    intro hlt
    obtain ⟨⟨ha,B,G,Z,E,hZ,hg,ht,herr⟩,_⟩ := Nat.sInf_mem (show S.Nonempty from ⟨d,hw⟩)
    have gap := two_cut_energy_gap e _ _ hc hi hn hm ha (exclude_signed hm hl' hlt.le hh)
      B G Z E (hz Z hZ _) (hz Z hZ _) hg ht
    unfold T at herr
    rw [support_energy,Fintype.card_fin,Nat.cast_ofNat] at herr
    have lt := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (Nat.cast_lt.mpr hlt : ((sInf S : ℕ):ℝ) < d)
        (by positivity) (by decide : 2 ≠ 0)) (show 0 < ε^2 * 3 by unfold ε; positivity)
    have eq : (d:ℝ)^2 * (ε^2 * 3) = 2 := by
      rw [show ε^2 * 3 = 2 / (d:ℝ)^2 from hE, mul_comm,div_mul_cancel₀ _ (by positivity)]
    rw [Nat.cast_one,mul_one] at gap
    exact (not_le_of_gt (lt.trans_eq eq)) (gap.trans (mul_le_mul_of_nonneg_left herr (sq_nonneg _)))
  refine ⟨aux (CPBound 2) (fun _ h => h) (fun _ h => cp_every_cut h),
    aux (EveryCut 2) (fun _ h => cp_every_cut h) (fun _ h => h),?_⟩
  let a := roundedBudget m 1 3 ε false
  obtain ⟨ha,haE,hr⟩ := roundedBudget_spec hm (by decide : 0 < 1) (by decide : 0 < 3) he false
  have hlo : Real.sqrt (1/3) / ε ≤ (a:ℝ) := by
    rw [div_le_iff₀ he,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    change ((1:ℕ):ℝ)/(a:ℝ)^2 ≤ ε^2 * ((3:ℕ):ℝ) at haE
    rw [Nat.cast_one,Nat.cast_ofNat,div_le_iff₀ (by positivity)] at haE
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
    exact haE.trans_eq (by ring)
  have hl' : 2*m+1 < a := by exact_mod_cast hlow.trans_le hlo
  apply lt_of_not_ge
  intro hle
  apply exclude_signed hm hl' hle hh
  simpa only [Bool.false_eq_true,false_and,or_false] using hr

end TongWorld.ArithmeticCuts
end
