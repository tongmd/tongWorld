import TongWorld.ResidueClass
import TongWorld.WindowSearch

/-! # A finite exponent rule for prescribed classes at all positive ranks -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- The least positive representative, including a zero residue. -/
def positiveResidue (M r : ℕ) : ℕ := if r % M = 0 then M else r % M

theorem positive_residue_spec {M r : ℕ} (hM : 0 < M) :
    0 < positiveResidue M r ∧ positiveResidue M r ≡ r [MOD M] ∧
    ∀ d : ℕ, 0 < d → d ≡ r [MOD M] → positiveResidue M r ≤ d := by
  unfold positiveResidue
  split_ifs with h
  · refine ⟨hM,show M % M = r % M by rw [Nat.mod_self,h],fun d hd he => ?_⟩
    exact Nat.le_of_dvd hd (Nat.dvd_of_mod_eq_zero ((show d % M = r % M from he).trans h))
  exact ⟨Nat.pos_of_ne_zero h,Nat.mod_modEq _ _,fun d _ he =>
    (show r % M = d % M from he.symm).trans_le (Nat.mod_le _ _)⟩

/-- At full rank the exact grid works on every positive denominator. -/
theorem multi_full_class (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m R M : ℕ} (hm : 2 ≤ m) (hR : Fintype.card I ≤ R) (hM : 0 < M) (r : ℕ) (ε : ℝ) :
    multiMinimum (fun i j : I => i+j) m R M r ε = positiveResidue M r := by
  obtain ⟨hd,hc,hmin⟩ := positive_residue_spec (r:=r) hM
  let s := {d | MultiFeasible (fun i j : I => i+j) m R d ε ∧ d ≡ r [MOD M]}
  obtain ⟨hp,a,b,c,A,G,E,ha,hg,hE⟩ := multi_multiple
    (multi_promote hR (multi_exact_upper I hm)) hd (one_dvd _)
  have h : positiveResidue M r ∈ s := by
    refine ⟨⟨hp,a,b,c,A,G,E,ha,hg,hE.trans ?_⟩,hc⟩
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  have hs := Nat.sInf_mem (s:=s) ⟨_,h⟩
  exact le_antisymm (Nat.sInf_le (s:=s) h) (hmin _ hs.1.1 hs.2)

/-- The same finite search as for unrestricted grids works whenever
the remaining class modulus is coprime to gcd(n,m). -/
theorem residue_all_ranks {n m R M r : ℕ} [NeZero n] [NeZero m]
    (hm : 2 ≤ m) (hr : 0 < R) (hM : 0 < M)
    (hc : Nat.Coprime (Nat.gcd n m) (M / Nat.gcd M r)) :
    ClassGrowth n m R M r (if R < n then cycleScan n m R R (n-1-R) else 0) := by
  split_ifs with hR
  · rw [cycle_scan_eq hm hr hR]
    exact residue_class_growth hm hr hR hM hc
  have ht (ε : ℝ) := multi_full_class (ZMod n) hm (R:=R) (by rw [ZMod.card]; omega) hM r ε
  have hpos := (positive_residue_spec (r:=r) hM).1
  constructor
  · refine ⟨(positiveResidue M r:ℝ)^R,(positiveResidue M r:ℝ)^R,
      by positivity,by positivity,fun ε _ _ => ?_⟩
    simp [ht]
  · simpa only [ht,Nat.cast_zero,zero_div] using
      (tendsto_const_nhds (x:=Real.log (positiveResidue M r:ℝ))).div_atTop
        (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)))

end TongWorld.ArithmeticCuts
