import TongWorld.RecordClass

/-! # Invariance of denominator profiles under additive isomorphism -/

namespace TongWorld.ArithmeticCuts

variable {I K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    [Fintype K] [DecidableEq K] [AddCommGroup K]

private theorem pullback_merge_feasible (e : I ≃+ K) {m d : ℕ} {ε : ℝ}
    (h : MergeFeasible (fun i j : K => i+j) m d ε) :
    MergeFeasible (fun i j : I => i+j) m d ε := by
  obtain ⟨hd,a,b,c,A,G,E,ha,hg,hE⟩ := h
  refine ⟨hd,a ∘ e,b ∘ e,c ∘ e,fun i j k => A (e i) (e j) (e k),
    fun i j k => G (e i) (e j) (e k),fun i j k => E (e i) (e j) (e k),
    fun i j k => ha (e i) (e j) (e k),?_,?_⟩
  · intro i j k
    simpa only [Function.comp_apply,← map_add,e.injective.eq_iff] using hg (e i) (e j) (e k)
  · rw [Fintype.card_congr e.toEquiv]
    refine le_trans (le_of_eq ?_) hE
    rw [← e.toEquiv.sum_comp (fun i => ∑ j, ∑ k, E i j k ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.toEquiv.sum_comp (fun j => ∑ k, E (e.toEquiv i) j k ^ 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact e.toEquiv.sum_comp (fun k => E (e i) (e j) k ^ 2)

/-- Relabelling by an additive isomorphism preserves each feasible denominator. -/
theorem equiv_merge_feasible (e : I ≃+ K) (m d : ℕ) (ε : ℝ) :
    MergeFeasible (fun i j : I => i+j) m d ε ↔
    MergeFeasible (fun i j : K => i+j) m d ε :=
  ⟨pullback_merge_feasible e.symm,pullback_merge_feasible e⟩

/-- The feasible sets agree before taking infima, even if they are empty. -/
theorem equiv_class_minimum (e : I ≃+ K) (m L r : ℕ) (ε : ℝ) :
    classMinimum (fun i j : I => i+j) m L r ε =
    classMinimum (fun i j : K => i+j) m L r ε := by
  unfold classMinimum
  exact congrArg sInf (Set.ext fun d => and_congr_left' (equiv_merge_feasible e m d ε))

end TongWorld.ArithmeticCuts
