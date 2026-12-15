import TongWorld.RootScale

/-! # Precision for a diagonal with at most d triples -/

namespace TongWorld.ArithmeticCuts

/-- With K triples and the two-unit tolerance, the squared precision
scale is d²/(2K), which is at least d/2 when K does not exceed d. -/
theorem small_window_scale {d K B : ℕ} (hk : 0 < K) (hkd : K ≤ d) (hb : 2*B^2 < d) :
    let u := Real.sqrt ((1:ℝ)/(3*K:ℕ)) / rootTolerance d
    u^2 = (d:ℝ)^2/(2*K) ∧ (B:ℝ) < u := by
  intro u
  have hd : 0 < d := hk.trans_le hkd
  have hu : u^2 = (d:ℝ)^2/(2*K) := by
    unfold u rootTolerance
    rw [div_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    field_simp
    ring
  refine ⟨hu, lt_of_pow_lt_pow_left₀ 2 (by unfold u rootTolerance; positivity) ?_⟩
  rw [hu, lt_div_iff₀' (by positivity : (0:ℝ) < 2*K), mul_right_comm]
  have hlt : 2*B^2*K < d^2 := by
    rw [sq d]
    exact (Nat.mul_lt_mul_of_pos_right hb hk).trans_le (Nat.mul_le_mul_left _ hkd)
  exact_mod_cast hlt

/-- For d triples the squared scale reduces to d/2. -/
theorem linear_scale {d B : ℕ} (hd : 0 < d) (hb : 2*B^2 < d) :
    let u := Real.sqrt ((1:ℝ)/(3*d:ℕ)) / rootTolerance d
    u^2 = (d:ℝ)/2 ∧ (B:ℝ) < u := by
  obtain ⟨hu,hlt⟩ := small_window_scale hd le_rfl hb
  refine ⟨hu.trans ?_,hlt⟩
  field_simp
  ring

end TongWorld.ArithmeticCuts
