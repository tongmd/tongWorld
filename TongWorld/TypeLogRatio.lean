import TongWorld.StatisticalStructure

/-! # Concentration and logarithmic posterior odds for finitely many types -/

namespace TongWorld
open Filter
open scoped Topology

/-- Typewise logarithmic growth rates determine both the limiting mass of
the unique best type and the exponential rate of every competing type's odds. -/
theorem effective_type_concentration {I : Type*} [Fintype I]
    (Z : I → ℕ → ℝ) (score : I → ℝ) (j : I)
    (hpos : ∀ i, ∀ᶠ n in atTop, 0 < Z i n)
    (hrate : ∀ i, Tendsto (fun n => Real.log (Z i n) / (n : ℝ)) atTop (𝓝 (score i)))
    (hbest : ∀ i, i ≠ j → score i < score j) :
    Tendsto (fun n => normalize (fun i => Z i n) j) atTop (𝓝 1) ∧
    ∀ i, i ≠ j → Tendsto (fun n => Real.log
      (normalize (fun a => Z a n) i / normalize (fun a => Z a n) j) / (n : ℝ))
      atTop (𝓝 (score i - score j)) := by
  classical
  have hlog (i : I) : Tendsto (fun n => Real.log (Z i n / Z j n) / (n : ℝ))
      atTop (𝓝 (score i - score j)) := by
    refine ((hrate i).sub (hrate j)).congr' ?_
    filter_upwards [hpos i,hpos j] with n hi hj
    rw [Real.log_div hi.ne' hj.ne',sub_div]
  constructor
  · have hrel (i : I) (hi : i ≠ j) :
        Tendsto (fun n => Z i n / Z j n) atTop (𝓝 0) := by
      have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have ht := hn.atTop_mul_neg (sub_neg.mpr (hbest i hi)) (hlog i)
      refine (Real.tendsto_exp_atBot.comp ht).congr' ?_
      filter_upwards [hpos i,hpos j,eventually_gt_atTop 0] with n hi' hj hn'
      change Real.exp ((n : ℝ) * (Real.log (Z i n / Z j n) / n)) = Z i n / Z j n
      rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn').ne',Real.exp_log (div_pos hi' hj)]
    have hc := finite_ratio_concentration (Finset.univ.erase j)
      (fun i n => Z i n / Z j n) (fun i hi => hrel i (Finset.mem_erase.mp hi).1)
    refine hc.congr' ?_
    filter_upwards [hpos j] with n hj
    exact (normalize_at_pivot (fun i => Z i n) j hj.ne').symm
  · intro i _
    refine (hlog i).congr' ?_
    filter_upwards [eventually_all.mpr hpos] with n hn
    have htotal : 0 < ∑ a, Z a n :=
      Finset.sum_pos (fun a _ => hn a) ⟨j,Finset.mem_univ _⟩
    simp only [normalize,div_div_div_cancel_right₀ htotal.ne']

end TongWorld
