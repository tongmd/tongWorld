import TongWorld.LorentzBoost
import TongWorld.DiamondMeasure

/-! # Exact diamond volume for arbitrary causally related endpoints
The timelike reduction uses a constructed Lorentz boost and its proved
Jacobian. A null diamond is contained in a measurable null hyperplane.
-/
namespace TongWorld
open MeasureTheory Set

private instance (d : ℕ) : Measure.IsAddHaarMeasure
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) := by
  rw [Measure.volume_eq_prod]
  infer_instance

def causalDiamond {E : Type*} [NormedAddCommGroup E] (P Q : ℝ × E) : Set (ℝ × E) :=
  {R | futureCausal (R-P) ∧ futureCausal (Q-R)}

private theorem causalDiamond_measurable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (P Q : ℝ × E) :
    MeasurableSet (causalDiamond P Q) := by
  have h₁ : Continuous (fun R : ℝ × E => ‖R.2-P.2‖) := by fun_prop
  have h₂ : Continuous (fun R : ℝ × E => R.1-P.1) := by fun_prop
  have h₃ : Continuous (fun R : ℝ × E => ‖Q.2-R.2‖) := by fun_prop
  have h₄ : Continuous (fun R : ℝ × E => Q.1-R.1) := by fun_prop
  exact (isClosed_le h₁ h₂).measurableSet.inter (isClosed_le h₃ h₄).measurableSet

private theorem causalDiamond_rest (d : ℕ) (s : ℝ) :
    causalDiamond (0 : ℝ × EuclideanSpace ℝ (Fin d)) (s,0) = restCausalDiamond d s := by
  ext p
  change (‖p.2-0‖ ≤ p.1-0 ∧ ‖0-p.2‖ ≤ s-p.1) ↔
    (0 ≤ p.1 ∧ p.1 ≤ s ∧ ‖p.2‖ ≤ min p.1 (s-p.1))
  simp only [sub_zero,zero_sub,norm_neg,le_min_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨(norm_nonneg _).trans h₁,by linarith [norm_nonneg p.2],h₁,h₂⟩
  · rintro ⟨_,_,h₁,h₂⟩
    exact ⟨h₁,h₂⟩

private theorem causalDiamond_translation (d : ℕ)
    (P Q : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (causalDiamond P Q) = volume (causalDiamond 0 (Q-P)) := by
  have hset : causalDiamond P Q = (fun R => R-P) ⁻¹' causalDiamond 0 (Q-P) := by
    ext R
    simp only [causalDiamond,mem_preimage,mem_setOf_eq,sub_zero]
    rw [show Q-P-(R-P) = Q-R by abel]
  rw [hset]
  exact (measurePreserving_sub_right volume P).measure_preimage (causalDiamond_measurable 0 (Q-P)).nullMeasurableSet

private theorem causalDiamond_rest_reduction (d : ℕ)
    (Q : ℝ × EuclideanSpace ℝ (Fin d)) (hQ : ‖Q.2‖ < Q.1) :
    volume (causalDiamond 0 Q) =
      volume (restCausalDiamond d (Real.sqrt (minkowskiSquare Q))) := by
  obtain ⟨F,hF,hcone,hrest⟩ := exists_rest_lorentz_boost Q hQ
  have hset : causalDiamond 0 Q = F ⁻¹'
      causalDiamond 0 (Real.sqrt (minkowskiSquare Q),0) := by
    ext R
    simp only [causalDiamond,mem_preimage,mem_setOf_eq,sub_zero]
    rw [← hrest,← map_sub,hcone R,hcone (Q-R)]
  rw [hset,hF.measure_preimage (causalDiamond_measurable _ _).nullMeasurableSet,causalDiamond_rest]

private theorem linear_graph_volume_zero (d : ℕ) (e : EuclideanSpace ℝ (Fin d)) :
    volume {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 = @Inner.inner ℝ _ _ e p.2} = 0 := by
  have hm : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) |
      p.1 = @Inner.inner ℝ _ _ e p.2} := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm hm]
  have hs (x : EuclideanSpace ℝ (Fin d)) :
      (fun t : ℝ => (t,x)) ⁻¹' {p | p.1 = @Inner.inner ℝ _ _ e p.2} =
        {@Inner.inner ℝ _ _ e x} := by ext t; rfl
  simp_rw [hs,measure_singleton]
  exact lintegral_zero

/-- Null endpoints give a genuinely zero-measure diamond, including the
coincident case. This is a set-containment and Fubini proof. -/
theorem null_causal_diamond_volume (d : ℕ)
    (Q : ℝ × EuclideanSpace ℝ (Fin d)) (hQ : Q.1 = ‖Q.2‖) :
    volume (causalDiamond 0 Q) = 0 := by
  let e := ‖Q.2‖⁻¹ • Q.2
  have he : ‖e‖ ≤ 1 := by
    by_cases hz : Q.2 = 0
    · simp [e,hz]
    · have hn := norm_pos_iff.mpr hz
      simp [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),hn.ne']
  have hei : @Inner.inner ℝ _ _ e Q.2 = Q.1 := by
    rw [hQ]
    dsimp only [e]
    rw [inner_smul_left,real_inner_self_eq_norm_sq]
    by_cases hn : ‖Q.2‖ = 0
    · simp [hn]
    · field_simp
      ring
  have hi (x : EuclideanSpace ℝ (Fin d)) : @Inner.inner ℝ _ _ e x ≤ ‖x‖ := by
    calc
      _ ≤ |@Inner.inner ℝ _ _ e x| := le_abs_self _
      _ ≤ ‖e‖*‖x‖ := abs_real_inner_le_norm e x
      _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) he
  apply measure_mono_null (t := {p : ℝ × EuclideanSpace ℝ (Fin d) |
    p.1 = @Inner.inner ℝ _ _ e p.2}) _ (linear_graph_volume_zero d e)
  intro R hR
  have h₁ : ‖R.2‖ ≤ R.1 := by simpa [causalDiamond,futureCausal] using hR.1
  have h₂ : ‖Q.2-R.2‖ ≤ Q.1-R.1 := hR.2
  have hleft := hi R.2
  have hright := hi (Q.2-R.2)
  rw [inner_sub_right,hei] at hright
  change R.1 = @Inner.inner ℝ _ _ e R.2
  linarith

/-- Exact Lebesgue volume for arbitrary future-causal endpoints in every
positive spatial dimension, including null and coincident endpoints. -/
theorem general_causal_diamond_volume (d : ℕ) (hd : 0 < d)
    (P Q : ℝ × EuclideanSpace ℝ (Fin d)) (hPQ : futureCausal (Q-P)) :
    volume (causalDiamond P Q) = ENNReal.ofReal
      (spatialBallCoefficient d*(Real.sqrt (minkowskiSquare (Q-P)))^(d+1)/
        ((d+1 : ℝ)*2^d)) := by
  rw [causalDiamond_translation]
  rcases lt_or_eq_of_le hPQ with ht | he
  · rw [causalDiamond_rest_reduction d (Q-P) ht,
      rest_causal_diamond_volume d hd _ (Real.sqrt_nonneg _)]
  · rw [null_causal_diamond_volume d (Q-P) he.symm]
    have hs : minkowskiSquare (Q-P) = 0 := by unfold minkowskiSquare; rw [he,sub_self]
    simp [hs]

/-- Four-dimensional volume for arbitrary endpoints is πτ⁴/24, derived
from the actual boost and rest-frame integral. -/
theorem general_four_dimensional_diamond_volume
    (P Q : ℝ × EuclideanSpace ℝ (Fin 3)) (hPQ : futureCausal (Q-P)) :
    volume (causalDiamond P Q) =
      ENNReal.ofReal (Real.pi*(Real.sqrt (minkowskiSquare (Q-P)))^4/24) := by
  rw [causalDiamond_translation]
  rcases lt_or_eq_of_le hPQ with ht | he
  · rw [causalDiamond_rest_reduction 3 (Q-P) ht,
      four_dimensional_diamond_volume _ (Real.sqrt_nonneg _)]
  · rw [null_causal_diamond_volume 3 (Q-P) he.symm]
    have hs : minkowskiSquare (Q-P) = 0 := by unfold minkowskiSquare; rw [he,sub_self]
    simp [hs]

end TongWorld
