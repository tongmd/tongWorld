import TongWorld.SparsePressure

/-! # Gibbs observables averaged over graphs with equal weights -/

noncomputable section
namespace TongWorld
open MeasureTheory Filter Topology

variable {n j M : ℕ} {γ b δ : ℝ}

def amplitudeEvent (n j : ℕ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {θ | δ ≤ Real.sqrt (harmonicPower j θ)}

theorem sparse_graph_susceptibility (hj : 0 < j) (hγ : 0 ≤ γ) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (ht : γ*b < 1) (hn : 0 < n) (hM : (M:ℝ) ≤ γ*n) :
    (n:ℝ) * finiteMean (fun G : CircleGraphEnsemble n M =>
      graphGibbs G.val j b (harmonicPower j)) ≤ 4 / (1-γ*b)^2 := by
  have hi : Integrable (harmonicPower j) (circleProduct n) :=
    (integrable_const (1:ℝ)).mono' (harmonicPower_continuous j).aestronglyMeasurable
      (Eventually.of_forall fun θ => by
        obtain ⟨hl,hu⟩ := harmonicPower_mem j θ
        rwa [Real.norm_eq_abs, abs_of_nonneg hl])
  have h := average_gibbs_upper (M := M) hn hb hb' j (fun θ => (n:ℝ) * harmonicPower j θ)
    (hi.const_mul _) (fun θ => mul_nonneg (Nat.cast_nonneg _) (harmonicPower_mem j θ).1)
  refine le_trans (le_of_eq ?_) (h.trans (harmonicWeight_susceptibility hn hj hγ hb hM ht))
  rw [← finiteMean_const_mul]
  apply congrArg finiteMean
  funext G
  simp only [graphGibbs,mul_assoc,integral_const_mul,mul_div_assoc]

theorem sparse_graph_tail (hj : 0 < j) (hγ : 0 ≤ γ) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (ht : γ*b ≤ 1) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, (M:ℝ) ≤ γ*n →
      finiteMean (fun G : CircleGraphEnsemble n M =>
        graphGibbs G.val j b ((amplitudeEvent n j δ).indicator (fun _ => 1))) ≤
          Real.exp (-c*n) := by
  obtain ⟨c,hc,h⟩ := harmonicWeight_tail hγ hb ht hδ
  have hc' := half_pos hc
  have hlim : Tendsto (fun n : ℕ => Real.exp 1 * ((n:ℝ) * Real.exp (-(c/2)*n)))
      atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using
      (Real.summable_pow_mul_exp_neg_nat_mul 1 hc').tendsto_atTop_zero.const_mul (Real.exp 1)
  refine ⟨c/2,hc',?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hl hn
  intro M hM
  let S := amplitudeEvent n j δ
  have hm : MeasurableSet S := measurableSet_le measurable_const
    (harmonicPower_continuous j).sqrt.measurable
  have ha := average_gibbs_upper (M := M) hn hb hb' j (S.indicator (fun _ => 1))
    ((integrable_const _).indicator hm) (fun θ => Set.indicator_nonneg (fun _ _ => zero_le_one) θ)
  refine ha.trans ?_
  have he : (fun θ => S.indicator (fun _ => (1:ℝ)) θ * harmonicWeight j M b θ) =
      S.indicator (harmonicWeight j M b) := by
    funext θ
    by_cases hθ : θ ∈ S <;> simp [hθ]
  rw [he, integral_indicator hm]
  refine (h hn hj hM).trans ?_
  rw [show -c*(n:ℝ) = -(c/2)*n + -(c/2)*n by ring, Real.exp_add,
    ← mul_assoc, mul_assoc (Real.exp 1) (n:ℝ)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (le_of_lt hl)

end TongWorld
end
