import TongWorld.BinarySquareBudget
import TongWorld.BinaryCluster

/-! # All second-order limits for the binary coprime minimum -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
noncomputable section

variable {m : ℕ} {s ε : ℝ}

/-- Remove the leading cost 3/(4ε²) and measure the remainder in units of 1/ε. -/
def binaryExcess (m : ℕ) (ε : ℝ) : ℝ :=
  (ε^2 * (cyclicMinimum 2 m ε true:ℝ) - 3/4) / ε

private theorem excess_bound {d : ℕ} (he : 0 < ε)
    (h : ε^2 * (d:ℝ) ≤ (Real.sqrt (3/4) + ε*s)^2) :
    (ε^2 * (d:ℝ) - 3/4) / ε ≤ (2*Real.sqrt (3/4)+ε*s)*s := by
  rw [div_le_iff₀ he]
  linarith only [h,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)]

/-- Largest root gap plus the correction for the corner energy. -/
theorem binary_excess_bound (hm : 2 ≤ m) (hev : Even m) (he : 0 < ε) :
    let u := (binaryGap m:ℝ)+(m:ℝ)^2*ε
    0 ≤ binaryExcess m ε ∧ binaryExcess m ε ≤ (2*Real.sqrt (3/4)+ε*u)*u := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  let c := Real.sqrt (3/4)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨a,ha,hr,hl,hu⟩ := binary_root_near hm (c/ε+(m:ℝ)^2*ε) (by positivity)
  have hlow : c+(m:ℝ)^2*ε^2 ≤ (a:ℝ)*ε := by
    have h := mul_le_mul_of_nonneg_right hl he.le
    rw [add_mul,div_mul_cancel₀ _ he.ne'] at h
    linarith only [h]
  have hw : squareBudget m ε a := ⟨ha,hr,binary_threshold_upper hp (by positivity) he hlow⟩
  obtain ⟨hf,hcop⟩ := hw.feasible hm
  have hle := cyclic_minimum_le (coprime := true) hf (fun _ => hcop)
  have hhi : ε*a ≤ c+ε*((binaryGap m:ℝ)+(m:ℝ)^2*ε) := by
    have h := mul_le_mul_of_nonneg_right hu.le he.le
    rw [add_mul,add_mul,div_mul_cancel₀ _ he.ne'] at h
    linarith only [h]
  constructor
  · have h := (binary_even_window hm hev he).1
    rw [mul_comm] at h
    exact div_nonneg (sub_nonneg.mpr h) he.le
  · apply excess_bound he
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (sq_nonneg ε)).trans ?_
    rw [Nat.cast_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhi _

/-- For any fixed shift strictly between zero and the maximal gap, choose
tolerances placing the continuous threshold that far below a root. -/
theorem binary_root_shift (hm : 2 ≤ m) (hev : Even m) (hs : 0 < s)
    (hg : s < binaryGap m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      binaryExcess m ε = (2*Real.sqrt (3/4) + ε*s)*s := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  let c := Real.sqrt (3/4)
  have hc : 0 < c := by unfold c; positivity
  let η := min δ (min ((1/2000)/(m:ℝ)) (s/(m:ℝ)^2))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (s+c/η)
  obtain ⟨a,hk',hr,hgap⟩ := binary_root_gaps hm k
  have ha := hk.trans_le (Nat.cast_le.mpr hk')
  have hpos : 0 < (a:ℝ)-s := by linarith only [ha,show 0 < c/η by positivity]
  let ε := c / ((a:ℝ)-s)
  have he : 0 < ε := by unfold ε; positivity
  have hu : ε < η := by
    unfold ε
    rw [div_lt_iff₀ hpos,mul_comm,← div_lt_iff₀ hη]
    linarith only [ha]
  obtain ⟨hd,h₁,h₂⟩ := (lt_min_iff.mp hu).imp_right lt_min_iff.mp
  have hsmall := ((lt_div_iff₀ hp).mp h₁).le
  have hlow := ((lt_div_iff₀ (sq_pos_of_pos hp)).mp h₂).le
  have heq : (a:ℝ)*ε = c+ε*s := by
    have h : ((a:ℝ)-s)*ε = c := mul_div_cancel₀ c hpos.ne'
    linarith only [h]
  have hap : 0 < (a:ℝ) := by linarith only [hpos,hs]
  have hw : squareBudget m ε a :=
    ⟨Nat.cast_pos.mp hap,hr,binary_threshold_upper hp hap he
      (by rw [heq]; linarith only [mul_le_mul_of_nonneg_right hlow he.le])⟩
  obtain ⟨b,hb,⟨hb',hbr,hbE⟩,hmin⟩ := binary_coprime_rounding hm hev he hsmall
  have hba : b = a := by
    refine le_antisymm (hmin hw) (le_of_not_gt (fun hlt => ?_))
    have hs' := binary_threshold_lower hp (by positivity) he hbE
    have hgap' : (b:ℝ)+binaryGap m ≤ (a:ℝ) := by exact_mod_cast hgap b hbr hlt
    change c < (b:ℝ)*ε at hs'
    linarith only [heq,hs',mul_lt_mul_of_pos_left hg he,mul_le_mul_of_nonneg_right hgap' he.le]
  refine ⟨ε,he,hd,?_⟩
  unfold binaryExcess
  rw [hb,hba,Nat.cast_pow,← mul_pow,mul_comm ε,heq,div_eq_iff he.ne']
  unfold c
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)]

/-- The second-order coefficient has a whole interval of cluster points.
The upper endpoint is √3 times the longest gap between roots. -/
theorem binary_excess_limits (hm : 2 ≤ m) (hev : Even m) :
    {x | MapClusterPt x (𝓝[>] 0) (binaryExcess m)} =
      Set.Icc 0 (Real.sqrt 3 * binaryGap m) := by
  have hroot : Real.sqrt 3 = 2*Real.sqrt (3/4) := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)]
  rw [hroot]
  have hp : (0:ℝ) < binaryGap m := Nat.cast_pos.mpr (by unfold binaryGap; omega)
  let c := 2*Real.sqrt (3/4)
  have hc : 0 < c := by unfold c; positivity
  have hzero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  let u := fun ε => (binaryGap m:ℝ)+(m:ℝ)^2*ε
  have hu : Tendsto u (𝓝[>] 0) (𝓝 (binaryGap m:ℝ)) := by
    simpa only [u,mul_zero,add_zero] using ((hzero.const_mul ((m:ℝ)^2)).const_add (binaryGap m:ℝ))
  apply binary_cluster_interval (u := fun ε => (c+ε*u ε)*u ε) (mul_pos hc hp)
  · simpa only [zero_mul,add_zero] using (((hzero.mul hu).const_add c).mul hu)
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact binary_excess_bound hm hev he
  · intro y hy hy'
    let s := y/c
    have hs : 0 < s := div_pos hy hc
    have hg : s < binaryGap m := (div_lt_iff₀ hc).mpr (by rw [mul_comm]; exact hy')
    refine ⟨fun ε => (c+ε*s)*s,?_,binary_root_shift hm hev hs hg⟩
    have heq : c*s = y := mul_div_cancel₀ _ hc.ne'
    simpa only [zero_mul,add_zero,heq] using (((hzero.mul_const s).const_add c).mul_const s)

end
end TongWorld.ArithmeticCuts
