import TongWorld.RecordDenominators
import TongWorld.RecordContraction

/-! # Exact gcd with the modulus at high precision -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
variable {I : Type*} [Fintype I] [DecidableEq I] {m d : ℕ} {ε : ℝ}

/-- If multiplying every numerator by n clears the factor q of a least
denominator, then q divides n. Otherwise the remainder produces a
smaller positive denominator for exactly the same product. -/
theorem minimum_clearing {D : I → I → I} (a b c : I → ℝ) (A G : I → I → I → ℤ)
    (E : I → I → I → ℝ) (hd : 0 < d)
    (ha : ∀ i j k, a i*b j*c k = (A i j k:ℝ)/d)
    (ht : ∀ i j k, a i*b j*c k + (m:ℝ)*G i j k + E i j k =
      if D i j=k then 1 else 0)
    (hE : (∑ i, ∑ j, ∑ k, E i j k ^ 2) ≤ ε^2 * (Fintype.card I:ℝ)^2)
    (hmin : d = mergeMinimum D m ε false)
    (q n : ℕ) (hq : q ∣ d)
    (hclear : ∀ i j k, (q:ℤ) ∣ (n:ℤ)*A i j k) : q ∣ n := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have hr : 0 < n%q := Nat.pos_of_ne_zero hne
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hd
  obtain ⟨t,hqt⟩ := hq
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hqt; omega)
  choose P hP using hclear
  have hf : MergeFeasible D m ((n%q)*t) ε := by
    refine ⟨by positivity,a,b,c,fun i j k => P i j k - (n/q:ℕ)*A i j k,G,E,?_,ht,hE⟩
    intro i j k
    rw [ha,hqt,div_eq_div_iff (by positivity) (by positivity)]
    have heq : ((n%q:ℕ):ℝ) + (q:ℝ)*(↑(n/q:ℕ):ℝ) = n := by
      exact_mod_cast Nat.mod_add_div n q
    have hz : (n:ℝ)*A i j k = (q:ℝ)*P i j k := by exact_mod_cast hP i j k
    simp only [Nat.cast_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    linear_combination (A i j k:ℝ)*t*heq + (t:ℝ)*hz
  have hl := merge_minimum_le (r := false) hf (by simp)
  rw [← hmin,hqt] at hl
  exact (not_lt_of_ge hl) (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt n hq0) ht0)

variable {H : Type*} [Group H] [MulAction H I]
    (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)
include ht hD

/-- In the small-volume regime any feasible denominator must contain
the full gcd of the record count and the modulus. At an unrestricted
minimum there are no further common factors with the modulus. -/
theorem record_grid_gcd (he : 0 < ε) (hf : MergeFeasible D m d ε)
    (hs : (d:ℝ)*(Real.sqrt (Fintype.card I)*ε)^Fintype.card I < 1) :
    Nat.gcd (Fintype.card I) m ∣ d ∧
    (d = mergeMinimum D m ε false → Nat.gcd d m = Nat.gcd (Fintype.card I) m) := by
  letI := RecordMerge.recordGroup o D ht hD
  obtain ⟨hd,a,b,c,A,G,E,ha,h,hE⟩ := hf
  obtain ⟨hsupp,hall⟩ := addition_grid_residues a b c A G E hd he ha h hE hs
  have hdiv : Nat.gcd (Fintype.card I) m ∣ d := by
    apply Int.natCast_dvd_natCast.mp
    have h₁ := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (Fintype.card I) m))
      (hsupp o o)
    have h₂ := dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (Fintype.card I) m)) (A o o (o+o))
    exact (dvd_sub_left h₂).mp h₁
  refine ⟨hdiv, fun hmin => Nat.dvd_antisymm ?_ (Nat.dvd_gcd hdiv (Nat.gcd_dvd_right _ _))⟩
  have h₀ := Nat.gcd_dvd_left d m
  exact Nat.dvd_gcd (minimum_clearing a b c A G E hd ha h hE hmin _ _ h₀
    (hall _ (Nat.gcd_dvd_right d m) h₀)) (Nat.gcd_dvd_right d m)

/-- If the common part is missing, the extra inverse power has a lower
constant independent of the modulus. -/
theorem record_missing_gcd (he : 0 < ε) (hf : MergeFeasible D m d ε)
    (hmiss : ¬ Nat.gcd (Fintype.card I) m ∣ d) :
    1 ≤ (d:ℝ)*(Real.sqrt (Fintype.card I)*ε)^Fintype.card I :=
  le_of_not_gt fun hs => hmiss (record_grid_gcd o D ht hD he hf hs).1

/-- As precision increases the gcd of the unrestricted minimum with
the modulus eventually stabilizes at the gcd of the order and the modulus. -/
theorem record_minimum_gcd (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Nat.gcd (mergeMinimum D m ε false) m =
      Nat.gcd (Fintype.card I) m := by
  obtain ⟨_,C,_,_,hb⟩ := record_denominator_bounds o D ht hD hn hm false
  let K := (Real.sqrt (Fintype.card I))^Fintype.card I
  have hlim : Tendsto (fun ε : ℝ => C * ε * K) (𝓝[>] 0) (𝓝 0) := by
    have hε : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hε.const_mul C).mul_const K
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3),
    hlim.eventually (gt_mem_nhds zero_lt_one)] with ε he hε
  have hu := (hb ε he.1 he.2).2
  simp only [show recordExponent (Fintype.card I) m false = Fintype.card I-1 by
    simp [recordExponent]] at hu
  have hx := mul_le_mul_of_nonneg_right hu he.1.le
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card I)] at hx
  have hl := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (show 0 ≤ K by
    unfold K; positivity)) hε
  have hf := (merge_minimum_spec o D ht hD hm he.1 false).1
  refine (record_grid_gcd o D ht hD he.1 hf ?_).2 rfl
  rw [mul_pow,mul_comm ((Real.sqrt (Fintype.card I))^_),← mul_assoc]
  exact hl

end TongWorld.ArithmeticCuts
