import TongWorld.SparseEdgeSum

/-! # Invariance of the angular partition under positive harmonic scaling -/

noncomputable section
namespace TongWorld

open MeasureTheory
open private circleProduct_harmonic_scaling from TongWorld.ConfigurationLawSelection

/-- Every positive harmonic gives the same average of continuous functions of
the squared empirical order parameter, including in the empty product. -/
theorem harmonicPower_integral {n j : ℕ} (hj : 0 < j) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ θ, f (harmonicPower j θ) ∂circleProduct n) =
      ∫ θ, f (orderParamSq θ) ∂circleProduct n := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine circleProduct_harmonic_scaling hj (fun θ : Fin n → ℝ => f (orderParamSq θ))
    (hf.comp (by unfold orderParamSq; fun_prop))
    ⟨C, fun θ => hC _ (orderParamSq_mem_Icc θ)⟩ ?_
  intro i θ t
  have h (g : ℝ → ℝ) (hg : Function.Periodic g (2 * Real.pi)) (k : Fin n) :
      g (Function.update θ i (t + 2 * Real.pi) k) = g (Function.update θ i t k) := by
    by_cases hk : k = i
    · subst k
      simpa only [Function.update_self] using hg t
    · simp only [Function.update_of_ne hk]
  simp only [orderParamSq, h Real.cos Real.cos_periodic, h Real.sin Real.sin_periodic]

theorem harmonicWeight_eq_partition {n j : ℕ} (hj : 0 < j) (M : ℕ) (b : ℝ) :
    (∫ θ, harmonicWeight j M b θ ∂circleProduct n) = circlePartition n M b :=
  harmonicPower_integral (n := n) hj (f := fun x => (1 + b * x) ^ M) (by fun_prop)

end TongWorld
end
