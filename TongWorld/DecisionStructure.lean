import Mathlib

/-! # Exact finite compatibility decisions
The joint mass p(record, target) supplies the decision task. Maximizing success
does not posit that a particular record is temporal or that it is inexpensive. -/
namespace TongWorld
open scoped BigOperators

noncomputable def decisionSuccess {R Y : Type*} [Fintype R]
    (p : R → Y → ℝ) (δ : R → Y) : ℝ := ∑ r, p r (δ r)

/-- The operational event probability is exactly the selected joint mass. -/
theorem decision_event_probability {R Y : Type*} [Fintype R] [Fintype Y]
    [DecidableEq Y] (p : R → Y → ℝ) (δ : R → Y) :
    (∑ r, ∑ y, if δ r = y then p r y else 0) = decisionSuccess p δ := by
  simp [decisionSuccess]

/-- A deterministic Bayes policy exists and maximizes the actual success sum. -/
theorem finite_bayes_policy {R Y : Type*} [Fintype R] [Fintype Y] [Nonempty Y]
    (p : R → Y → ℝ) :
    ∃ δ : R → Y, (∀ r y, p r y ≤ p r (δ r)) ∧
      ∀ γ : R → Y, decisionSuccess p γ ≤ decisionSuccess p δ := by
  classical
  have hm : ∀ r, ∃ y, ∀ z, p r z ≤ p r y := by
    intro r
    obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ (p r) Finset.univ_nonempty
    exact ⟨y, fun z => hy z (Finset.mem_univ z)⟩
  choose δ hδ using hm
  refine ⟨δ, hδ, ?_⟩
  intro γ
  exact Finset.sum_le_sum (fun r _ => hδ r (γ r))

/-- Randomizing actions cannot exceed a maximizing deterministic policy when
success is a linear expectation of the same finite joint law. -/
theorem randomized_decision_bound {R Y : Type*} [Fintype R] [Fintype Y]
    (p q : R → Y → ℝ) (δ : R → Y)
    (hq : ∀ r y, 0 ≤ q r y) (hs : ∀ r, ∑ y, q r y = 1)
    (hδ : ∀ r y, p r y ≤ p r (δ r)) :
    (∑ r, ∑ y, q r y * p r y) ≤ decisionSuccess p δ := by
  apply Finset.sum_le_sum
  intro r _
  calc
    _ ≤ ∑ y, q r y * p r (δ r) := Finset.sum_le_sum
      (fun y _ => mul_le_mul_of_nonneg_left (hδ r y) (hq r y))
    _ = p r (δ r) := by rw [← Finset.sum_mul, hs r, one_mul]

/-- Marginalizing a fine record agrees with composing a coarse policy with
the actual forgetting map. -/
theorem coarse_policy_success {F C Y : Type*} [Fintype F] [Fintype C]
    [DecidableEq C] (p : F → Y → ℝ) (forget : F → C) (δ : C → Y) :
    decisionSuccess (fun c y => ∑ f, if forget f = c then p f y else 0) δ =
      decisionSuccess p (δ ∘ forget) := by
  unfold decisionSuccess
  rw [Finset.sum_comm]
  simp [Function.comp_def]

/-- Every coarse-record decision is dominated by an optimal fine-record
decision, using the aggregated joint distribution rather than just a decoder. -/
theorem finer_record_bayes_advantage {F C Y : Type*}
    [Fintype F] [Fintype C] [Fintype Y] [Nonempty Y] [DecidableEq C]
    (p : F → Y → ℝ) (forget : F → C) :
    ∃ δ : F → Y, ∀ γ : C → Y,
      decisionSuccess (fun c y => ∑ f, if forget f = c then p f y else 0) γ ≤
        decisionSuccess p δ := by
  obtain ⟨δ, _, hδ⟩ := finite_bayes_policy p
  refine ⟨δ, fun γ => ?_⟩
  rw [coarse_policy_success]
  exact hδ (γ ∘ forget)

end TongWorld
