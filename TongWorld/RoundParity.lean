import TongWorld.RoundBudget

/-! # The parity gap at an even integral threshold -/

noncomputable section
namespace TongWorld.ArithmeticCuts

theorem round_even_scale {s N u : ℕ} (hs : 0 < s) (hn : 0 < N) (hu : 0 < u) :
    Real.sqrt ((s:ℝ)/N) / (Real.sqrt ((s:ℝ)/N) / u) = u := by
  have hp : 0 < Real.sqrt ((s:ℝ)/N) := by positivity
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr hu
  apply (div_eq_iff (div_pos hp hu').ne').mpr
  rw [mul_comm,div_mul_cancel₀ _ hu'.ne']

/-- At every positive even threshold, excluding zero modulo two costs
exactly one extra unit of denominator. -/
theorem round_even_pair {s N u : ℕ} (hs : 0 < s) (hn : 0 < N)
    (hu : 0 < u) (heven : Even u) :
    let ε := Real.sqrt ((s:ℝ)/N) / u
    roundedBudget 2 s N ε true = u ∧ roundedBudget 2 s N ε false = u+1 := by
  let ε := Real.sqrt ((s:ℝ)/N) / u
  have he : 0 < ε := by unfold ε; positivity
  have hE : ε^2*N = (s:ℝ)/u^2 := by
    unfold ε
    rw [div_pow,Real.sq_sqrt (by positivity),div_right_comm,div_mul_cancel₀ _ (by positivity)]
  have hlo (a : Bool) : u ≤ roundedBudget 2 s N ε a := by
    obtain ⟨hd,h,_⟩ := roundedBudget_spec (m := 2) le_rfl hs hn he a
    rw [hE] at h
    by_contra! hlt
    apply (not_lt_of_ge h)
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (Nat.cast_lt.mpr hlt)
        (by positivity) (by decide)) (by positivity))
  have hdiv : 2 ∣ u := even_iff_two_dvd.mp heven
  refine ⟨le_antisymm ?_ (hlo true),?_⟩
  · unfold roundedBudget
    apply Nat.sInf_le
    exact ⟨hu,hE.symm.le,Or.inr (Or.inr ⟨rfl,hdiv⟩)⟩
  · change roundedBudget 2 s N ε false = u+1
    have hhi : roundedBudget 2 s N ε false < u+2 := by
      have h := roundedBudget_lt (m := 2) le_rfl hs hn he false
      rw [show Real.sqrt ((s:ℝ)/N) / ε = u from round_even_scale hs hn hu] at h
      exact_mod_cast h
    have hlo' := hlo false
    have hres := (roundedBudget_spec (m := 2) le_rfl hs hn he false).2.2
    simp only [Nat.cast_ofNat, Bool.false_eq_true, false_and, or_false] at hres
    omega

end TongWorld.ArithmeticCuts
end
