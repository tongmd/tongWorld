import TongWorld.LatticeWalkKernel

/-! # Actual nearest-neighbor path counts and finite expected return counts -/
namespace TongWorld.LatticeWalk
open scoped BigOperators ENNReal

/-- The probability that a uniformly chosen word of `n` nearest-neighbor
steps carries `x` to the origin: the number of such words divided by `(2d)^n`. -/
noncomputable def uniformWordReturnProbability (d n : ℕ) (x : Site d) : ℝ :=
  (∑ w : Fin n → Dir d, if x + ∑ j, dirVec (w j) = 0 then (1 : ℝ) else 0) /
    (2*(d : ℝ))^n

set_option maxHeartbeats 800000 in
/-- The recursively constructed transition kernel equals the explicit
uniform finite-word probability, so its tail estimates concern the actual
simple symmetric nearest-neighbor walk. -/
theorem kernel_eq_uniform_word_probability (d : ℕ) (hd : 0 < d) (n : ℕ) :
    ∀ x : Site d, srwHeat d n x = uniformWordReturnProbability d n x := by
  classical
  have hD : (2*(d : ℝ)) ≠ 0 := by positivity
  induction n with
  | zero => intro x; simp [srwHeat, uniformWordReturnProbability]
  | succ n ih =>
    intro x
    have hsum : (∑ w : Fin (n+1) → Dir d,
        if x + ∑ j, dirVec (w j) = 0 then (1:ℝ) else 0) =
        ∑ a : Dir d, ∑ w : Fin n → Dir d,
          if (x+dirVec a)+∑ j, dirVec (w j) = 0 then (1:ℝ) else 0 := by
      have h := (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Dir d))
        (fun p => if x + ∑ j, dirVec ((Fin.cons p.1 p.2 : Fin (n+1) → Dir d) j) = 0
          then (1:ℝ) else 0)
        (fun w => if x + ∑ j, dirVec (w j) = 0 then (1:ℝ) else 0)
        (fun _ => rfl)).symm
      rw [h,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro w _
      rw [Fin.sum_univ_succ]
      simp [← add_assoc]
    have hrec : srwHeat d (n+1) x = (∑ a : Dir d, srwHeat d n (x+dirVec a))/(2*d) := by
      rw [srwHeat_succ, walkOp, nbrSum, Fintype.sum_prod_type]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      have hp : dirVec ((i,true) : Dir d) = unit i := by
        ext j
        by_cases hji : j=i
        · subst j; simp [dirVec,unit]
        · simp [dirVec,unit,hji]
      have hm : dirVec ((i,false) : Dir d) = -unit i := by
        ext j
        by_cases hji : j=i
        · subst j; simp [dirVec,unit]
        · simp [dirVec,unit,hji]
      rw [hp,hm,← sub_eq_add_neg]
    rw [hrec]
    simp_rw [ih,uniformWordReturnProbability]
    rw [hsum,← Finset.sum_div,div_div,pow_succ]

set_option maxHeartbeats 800000 in
/-- For every spatial dimension greater than two and every target, the actual
return-probability series is summable. The n^(-d/2) bound is derived in the
kernel module, not postulated as a hypothesis. -/
theorem high_dimensional_visits_summable (d : ℕ) (hd : 3 ≤ d) (x : Site d) :
    Summable (fun n : ℕ => uniformWordReturnProbability d n x) := by
  have hd0 : 0 < d := by omega
  have hp : -(d : ℝ)/2 < -1 := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hs : Summable (fun n : ℕ =>
      (Real.sqrt 2 ^ d * greenConst d) * (n : ℝ)^(-(d : ℝ)/2)) :=
    (Real.summable_nat_rpow.mpr hp).mul_left (Real.sqrt 2 ^ d * greenConst d)
  have hs' : Summable (fun n : ℕ =>
      (Real.sqrt 2 ^ d * greenConst d) * ((n+1 : ℕ) : ℝ)^(-(d : ℝ)/2)) :=
    (summable_nat_add_iff (f := fun n : ℕ =>
      (Real.sqrt 2 ^ d * greenConst d) * (n : ℝ)^(-(d : ℝ)/2)) 1).mpr hs
  have hker : Summable (fun n : ℕ => srwHeat d (n+1) x) :=
    Summable.of_nonneg_of_le (fun n => srwHeat_nonneg (d := d) (n+1) x)
      (fun n => srwHeat_sup_bound hd0 (R := n+1) (by omega) x) hs'
  have h : Summable (fun n : ℕ => srwHeat d n x) :=
    (summable_nat_add_iff (f := fun n : ℕ => srwHeat d n x) 1).mp hker
  exact h.congr (fun n => kernel_eq_uniform_word_probability d hd0 n x)

/-- The total expected number of visits is finite in the extended-nonnegative
sense. This is the Green-function transience criterion used by the manuscript. -/
theorem high_dimensional_expected_visits_finite (d : ℕ) (hd : 3 ≤ d) (x : Site d) :
    (∑' n : ℕ, ENNReal.ofReal (uniformWordReturnProbability d n x)) < ∞ := by
  have hn (n : ℕ) : 0 ≤ uniformWordReturnProbability d n x := by
    rw [← kernel_eq_uniform_word_probability d (by omega) n x]
    exact srwHeat_nonneg _ _
  rw [← ENNReal.ofReal_tsum_of_nonneg hn (high_dimensional_visits_summable d hd x)]
  exact ENNReal.ofReal_lt_top

end TongWorld.LatticeWalk
