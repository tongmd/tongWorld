import TongWorld.DisjointTriangleSelection
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Floor.Semiring

/-! The finite-size bounds retain the ratio of competing to ordered prior mass. -/
namespace TongWorld.TemporalSelection
open scoped BigOperators

noncomputable def triangleGap (n m : ℕ) (q₀ : ℝ) : ℝ :=
  q₀ * (1 - (1 - 1 / (8 * (n : ℝ) ^ 3)) ^ m)

private theorem triangleWitness_base (n : ℕ) [NeZero n] :
    0 < 1 - 1 / (8 * (n : ℝ) ^ 3) ∧ 1 - 1 / (8 * (n : ℝ) ^ 3) < 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hd : (1 : ℝ) < 8 * (n : ℝ) ^ 3 := by
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by simpa using pow_le_pow_left₀ zero_le_one hn 3
    linarith
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr hd),
    sub_lt_self _ (by positivity)⟩

theorem triangleGap_strictMono (n : ℕ) [NeZero n] {q₀ : ℝ} (hq₀ : 0 < q₀) :
    StrictMono (fun m => triangleGap n m q₀) := by
  obtain ⟨h₀, h₁⟩ := triangleWitness_base n
  intro m k hmk
  unfold triangleGap
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (pow_right_strictAnti₀ h₀ h₁ hmk) _) hq₀

theorem triangleGap_single (n : ℕ) (q₀ : ℝ) :
    triangleGap n 1 q₀ = q₀ / (8 * (n : ℝ) ^ 3) := by
  rw [triangleGap, pow_one, sub_sub_cancel, mul_one_div]

theorem disjoint_triangle_exponential_strict (n : ℕ) [NeZero n]
    {q₀ : ℝ} (hq₀ : 0 < q₀) {m k N : ℕ} (hmk : m < k) (hN : 0 < N) :
    Real.exp (-triangleGap n k q₀ * N) < Real.exp (-triangleGap n m q₀ * N) := by
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right
    (neg_lt_neg (triangleGap_strictMono n hq₀ hmk)) (by exact_mod_cast hN))

theorem all_success_exponential {p δ : ℝ} (hp : 0 ≤ p) (hg : p ≤ 1 - δ) (N : ℕ) :
    p ^ N ≤ Real.exp (-δ * N) := by
  rw [mul_comm (-δ), Real.exp_nat_mul]
  have he : 1 - δ ≤ Real.exp (-δ) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ)
  exact pow_le_pow_left₀ hp (hg.trans he) N

theorem operational_disjoint_triangles_exponential {n m : ℕ} [NeZero n]
    {edge : Fin n → Fin n → Prop} (t : Fin m → DirectedTriangle edge)
    (hd : ∀ i j, i ≠ j → Disjoint (t i).vertices (t j).vertices)
    (q : Fin (n + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (N : ℕ) :
    operationalSuccess edge (fun b => q (Fin.cast (by simp) b)) ^ N ≤
      Real.exp (-triangleGap n m (q 0) * N) := by
  apply all_success_exponential (operationalSuccess_nonneg _ _ (fun b => hq _))
  have h := operationalSuccess_disjoint_triangles_bound t hd
    (fun b => q (Fin.cast (by simp) b)) (fun b => hq _)
    (by rw [cast_budget_sum]; exact hsum)
  simpa only [triangleGap, Fintype.card_fin, Fin.cast_zero] using h

/-- Any positive prior ratio R and uniform positive one-task gap δ suffice at
N ≥ log(R/ε)/δ, including when the right-hand side is already negative. -/
theorem orderSelection_sample_sufficient {R ε δ : ℝ} (hR : 0 < R)
    (hε : 0 < ε) (hδ : 0 < δ) (N : ℕ)
    (hN : Real.log (R / ε) / δ ≤ N) :
    R * Real.exp (-δ * N) ≤ ε := by
  have hlog := (div_le_iff₀ hδ).mp hN
  have ht : Real.log (R / ε) - δ * N ≤ 0 := by linarith
  have he := Real.exp_le_one_iff.mpr ht
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hR hε), ← neg_mul,
    div_mul_eq_mul_div, div_le_one hε] at he
  exact he

/-- General finite posterior bound for a common gap (e.g. a minimum disjoint
triangle count), together with the explicit logarithmic sample condition. -/
theorem orderSelection_graded_sample_bound {W : Type*} [Fintype W]
    (μ p : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp : ∀ w, 0 ≤ p w)
    (hG : 0 < priorMass μ good) (hB : 0 < priorMass μ (fun w => ¬ good w))
    (hgood : ∀ w, good w → p w = 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hgap : ∀ w, ¬ good w → p w ≤ 1 - δ) (N : ℕ)
    (hN : Real.log ((priorMass μ (fun w => ¬ good w) / priorMass μ good) / ε) /
      δ ≤ (N : ℝ)) :
    1 - worldPosterior μ p good N ≤ ε := by
  let R := priorMass μ (fun w => ¬ good w) / priorMass μ good
  have hr : 0 ≤ 1 - δ := by
    by_contra h
    have he : ∀ w, good w := fun w => Classical.byContradiction
      (fun hw => h ((hp w).trans (hgap w hw)))
    simp [priorMass, he] at hB
  calc
    _ ≤ R * (1 - δ) ^ N := (worldPosterior_deficit μ p good hμ hp hG _ hgood hgap N).2
    _ ≤ R * Real.exp (-δ * N) :=
      mul_le_mul_of_nonneg_left (all_success_exponential hr le_rfl N) (div_pos hB hG).le
    _ ≤ ε := orderSelection_sample_sufficient (div_pos hB hG) hε hδ N hN

/-- Terms with different witnesses retain their own exponential rates. -/
theorem orderSelection_heterogeneous_deficit {W : Type*} [Fintype W]
    (μ p gap : W → ℝ) (good : W → Prop) [DecidablePred good]
    (hμ : ∀ w, 0 ≤ μ w) (hp : ∀ w, 0 ≤ p w)
    (hG : 0 < priorMass μ good) (hgood : ∀ w, good w → p w = 1)
    (hbad : ∀ w, ¬ good w → p w ≤ 1 - gap w) (N : ℕ) :
    1 - worldPosterior μ p good N ≤
      (∑ w, if ¬ good w then μ w * Real.exp (-gap w * N) else 0) /
      priorMass μ good := by
  let a := priorMass μ good
  let b := selectedMass μ p (fun w => ¬ good w) N
  have hb : 0 ≤ b := selectedMass_nonneg μ p _ hμ hp N
  have hab : 0 < a + b := add_pos_of_pos_of_nonneg hG hb
  rw [worldPosterior_exact_split μ p good hgood]
  change 1 - a / (a + b) ≤ _
  have he : 1 - a / (a + b) = b / (a + b) := by
    field_simp [hab.ne']
  rw [he]
  refine (div_le_div_of_nonneg_left hb hG (le_add_of_nonneg_right hb)).trans ?_
  apply div_le_div_of_nonneg_right _ hG.le
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : good w
  · simp [hw]
  · simp only [if_pos hw]
    exact mul_le_mul_of_nonneg_left (all_success_exponential (hp w) (hbad w hw) N) (hμ w)

/-- Explicit sample size for any support whose competitors contain at least
the indicated number of disjoint triangles. -/
theorem operational_triangle_graded_sample_bound {W : Type*} [Fintype W]
    {n m : ℕ} [NeZero n] (hm : 0 < m)
    (edge : W → Fin n → Fin n → Prop) (good : W → Prop) [DecidablePred good]
    (q : Fin (n + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (hq₀ : 0 < q 0)
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hG : 0 < priorMass μ good) (hB : 0 < priorMass μ (fun w => ¬ good w))
    (hgood : ∀ w, good w → DAG (edge w))
    (hbad : ∀ w, ¬ good w → ∃ t : Fin m → DirectedTriangle (edge w),
      ∀ i j, i ≠ j → Disjoint (t i).vertices (t j).vertices)
    {ε : ℝ} (hε : 0 < ε) :
    1 - worldPosterior μ (fun w => operationalSuccess (edge w)
        (fun b => q (Fin.cast (by simp) b))) good
      ⌈Real.log ((priorMass μ (fun w => ¬ good w) / priorMass μ good) / ε) /
        triangleGap n m (q 0)⌉₊ ≤ ε := by
  have hg0 : triangleGap n 0 (q 0) = 0 := by simp [triangleGap]
  have hg : 0 < triangleGap n m (q 0) := by
    simpa only [hg0] using triangleGap_strictMono n hq₀ hm
  refine orderSelection_graded_sample_bound μ _ good hμ
    (fun w => operationalSuccess_nonneg (edge w) _ (fun b => hq _)) hG hB
    (fun w hw => operationalSuccess_dag (edge w) (hgood w hw) _
      (by rw [cast_budget_sum]; exact hsum)) hg hε ?_ _ (Nat.le_ceil _)
  intro w hw
  obtain ⟨t, ht⟩ := hbad w hw
  have h := operationalSuccess_disjoint_triangles_bound t ht
    (fun b => q (Fin.cast (by simp) b)) (fun b => hq _)
    (by rw [cast_budget_sum]; exact hsum)
  simpa only [triangleGap, Fintype.card_fin, Fin.cast_zero] using h

/-- For a uniform tournament prior, the entropy cost is bounded by n². Thus
ceil(8 n³ (n² + log(1/ε)) / q₀) is sufficient, of order n⁵ for fixed ε and q₀. -/
theorem uniform_tournament_sample_bound {n : ℕ} [NeZero n]
    (q : Fin (n + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (hq₀ : 0 < q 0)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (hN : 8 * (n : ℝ) ^ 3 / q 0 * ((n : ℝ) ^ 2 + Real.log (1 / ε)) ≤ N) :
    1 - worldPosterior (fun _ => 1) (tournamentSuccess q) orderedPredicate N ≤ ε := by
  let δ : ℝ := q 0 / (8 * (n : ℝ) ^ 3)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hden : 0 < 8 * (n : ℝ) ^ 3 := by positivity
  have hd : 0 < δ := div_pos hq₀ hden
  have hr : 0 ≤ 1 - δ := (temporal_rate_mem_Ico q hq hsum hq₀).1
  have hG : 0 < priorMass (fun _ : TournamentWorld n => (1 : ℝ)) orderedPredicate := by
    rw [ordered_count_mass]
    exact_mod_cast Nat.factorial_pos n
  let R := priorMass (fun _ : TournamentWorld n => (1 : ℝ)) (fun w => ¬ orderedPredicate w) /
    priorMass (fun _ : TournamentWorld n => 1) orderedPredicate
  have hR : 0 ≤ R := div_nonneg (priorMass_nonneg _ _ (fun _ => zero_le_one)) hG.le
  have hRexp : R ≤ Real.exp ((n : ℝ) ^ 2) := by
    have hc : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      convert Real.add_one_le_exp (1 : ℝ) using 1; norm_num
    have hfact : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    dsimp [R]
    rw [ordered_count_mass, unordered_count_mass]
    calc
      _ ≤ (2 : ℝ) ^ n.choose 2 := by
        apply (div_le_iff₀ (zero_lt_one.trans_le hfact)).mpr
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (n.choose 2),
          mul_nonneg (sub_nonneg.mpr hfact)
            (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (n.choose 2))]
      _ ≤ Real.exp ((n : ℝ) ^ 2) := by
        apply (pow_le_pow_left₀ (by norm_num) h2 _).trans
        rw [← Real.exp_nat_mul, mul_one]
        exact Real.exp_le_exp.mpr hc
  have hthreshold : (n : ℝ) ^ 2 + Real.log (1 / ε) ≤ δ * N := by
    have hr' : 1 / δ = 8 * (n : ℝ) ^ 3 / q 0 := by
      rw [one_div]
      change (q 0 / (8 * (n : ℝ) ^ 3))⁻¹ = _
      rw [inv_div]
    have h' := (div_le_iff₀ hd).mp
      (show ((n : ℝ) ^ 2 + Real.log (1 / ε)) / δ ≤ N by
        rw [div_eq_mul_one_div, hr', mul_comm]
        exact hN)
    exact h'.trans_eq (mul_comm _ _)
  calc
    _ ≤ R * (1 - δ) ^ N := (worldPosterior_deficit _ _ _ (fun _ => zero_le_one)
      (tournamentSuccess_nonneg q hq) hG _ (tournamentSuccess_ordered q hsum)
      (tournamentSuccess_cyclic_bound q hq hsum) N).2
    _ ≤ R * Real.exp (-δ * N) :=
      mul_le_mul_of_nonneg_left (all_success_exponential hr le_rfl N) hR
    _ ≤ Real.exp ((n : ℝ) ^ 2) * Real.exp (-δ * N) :=
      mul_le_mul_of_nonneg_right hRexp (Real.exp_pos _).le
    _ ≤ ε := by
      rw [← Real.exp_add]
      have he := Real.exp_le_exp.mpr
        (show (n : ℝ) ^ 2 + -δ * N ≤ -Real.log (1 / ε) by linarith)
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hε), one_div, inv_inv] at he
      exact he

theorem uniform_tournament_at_explicit_sample_size {n : ℕ} [NeZero n]
    (q : Fin (n + 1) → ℝ) (hq : ∀ b, 0 ≤ q b) (hsum : ∑ b, q b = 1) (hq₀ : 0 < q 0)
    {ε : ℝ} (hε : 0 < ε) :
    1 - worldPosterior (fun _ => 1) (tournamentSuccess q) orderedPredicate
      ⌈8 * (n : ℝ) ^ 3 / q 0 * ((n : ℝ) ^ 2 + Real.log (1 / ε))⌉₊ ≤ ε :=
  uniform_tournament_sample_bound q hq hsum hq₀ hε _ (Nat.le_ceil _)

end TongWorld.TemporalSelection
