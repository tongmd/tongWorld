import TongWorld.SingleRounding
import TongWorld.SplitBudget

/-! # The optimal coefficient on a single cut

The mixed-residue family already obstructs every smaller coefficient for
the identity matrix. The proof also works when zero is an allowed residue.
-/

namespace TongWorld.ArithmeticCuts
open Filter Topology
open scoped Classical

theorem split_identity (n : ℕ) (restrict : Bool) :
    let d := splitDen n
    let m := splitMod n
    let ε := splitTolerance d
    identityMinimum 3 m 2 ε restrict = d ∧
      d < roundedBudget m 1 3 ε (!restrict) := by
  obtain ⟨hm,hd,hpq,hpd,hqd,hp1,hq1,_,hh⟩ := split_parameters n
  let d := splitDen n
  let m := splitMod n
  let ε := splitTolerance d
  have hcop : Nat.Coprime d m := (Nat.coprime_mul_iff_left.mpr ⟨hpd,hqd⟩).symm
  obtain ⟨he,_,hE⟩ := split_tolerance_scale hd
  have hu := split_upper (diagonalWords (Fin 3)) (Fintype.card_fin _)
    (by omega : 0 < 2*n+17) (by omega : 0 < 2*n+15) hd hpq hpd hqd hp1 hq1 hE.symm.le
  have hlo : d < roundedBudget m 1 3 ε (!restrict) := by
    unfold ε d m
    rw [split_budget]
    exact hh
  refine ⟨le_antisymm ?_ (le_of_not_gt ?_),hlo⟩
  · have hf := tensor_identity_lower (diagonalWords (Fin 3)) _ (diagonal_separates _ 0)
      (CPBound 2) (fun _ h => cp_every_cut h _) (Fintype.card_fin 3) (by decide : 0 < 1) hu
    unfold identityMinimum cutMinimum
    apply Nat.sInf_le
    exact ⟨hf,fun _ => hcop⟩
  · intro hlt
    have hf := (identity_minimum_spec (K := 1) (by decide) (N := 3) (R := 2)
      (by decide) hm he restrict).1
    let a := identityMinimum 3 m 2 ε restrict
    change a < d at hlt
    have hab : a < roundedBudget m 1 (1+2) ε (!restrict) := hlt.trans hlo
    have gap := identity_below_budget (s := 1) (R := 2) (d := a) (m := m) (ε := ε)
      hm restrict hf.1 hf.2 hab
    have hgap : 2 ≤ (a:ℝ)^2 * (ε^2 * 3) := by
      simpa only [Nat.reduceAdd,Nat.cast_one,Nat.cast_ofNat,mul_one] using gap
    have heq : (d:ℝ)^2 * (ε^2 * 3) = 2 := by
      rw [show ε^2 * 3 = 2 / (d:ℝ)^2 from hE, mul_comm,div_mul_cancel₀ _ (by unfold d; positivity)]
    have hpos : 0 < ε := he
    have hlt' : (a:ℝ)^2 < (d:ℝ)^2 :=
      pow_lt_pow_left₀ (Nat.cast_lt.mpr hlt) (by positivity) (by decide)
    exact (not_le_of_gt ((mul_lt_mul_of_pos_right hlt' (by positivity :
      0 < ε^2*3)).trans_eq heq)) hgap

/-- The single-cut threshold is already optimal at matrix size three and rank two. -/
theorem identity_threshold_iff (c : ℝ) (restrict : Bool) :
    (∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → c * m ≤ Real.sqrt (1/3) / ε →
      identityMinimum 3 m 2 ε restrict = roundedBudget m 1 3 ε (!restrict)) ↔
      3 / Real.sqrt 2 ≤ c := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hc
    obtain ⟨n,hn⟩ := (split_scale_limit.eventually (lt_mem_nhds hc)).exists
    obtain ⟨hm,hd,_⟩ := split_parameters n
    obtain ⟨he,hu,_⟩ := split_tolerance_scale hd
    have hlt := (lt_div_iff₀ (by positivity : (0:ℝ) < splitMod n)).mp hn
    obtain ⟨hmin,hstrict⟩ := split_identity n restrict
    exact hstrict.ne (hmin.symm.trans (h _ _ hm he (hlt.trans_eq hu.symm).le))
  · intro hc m ε hm he hu
    apply identity_uniform_rounding (s := 1) (R := 2) (by decide) (by decide) hm he
    change (3*(m:ℝ)-2)/Real.sqrt 2 < Real.sqrt (((1:ℕ):ℝ) / ((3:ℕ):ℝ)) / ε
    rw [Nat.cast_one,Nat.cast_ofNat]
    refine lt_of_lt_of_le ?_ hu
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m))
    rw [← mul_div_right_comm]
    exact div_lt_div_of_pos_right (sub_lt_self _ (by norm_num)) (by positivity)

end TongWorld.ArithmeticCuts
