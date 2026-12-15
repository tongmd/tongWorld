import TongWorld.PlaneObstruction
import TongWorld.OrderClasses

/-! # Costs of missing the square and divisibility of the unrestricted minimum -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {p m L r : ℕ} [Fact p.Prime]

theorem plane_size : 2 ≤ p^2 :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by decide) _)

theorem plane_grid_lower {d : ℕ} {ε : ℝ} (hpm : p ∣ m) (he : 0 < ε)
    (hf : MergeFeasible (fun i j : PrimePlane p => i+j) m d ε) (hd : ¬ p^2 ∣ d) :
    1/(2*(((p^2:ℕ):ℝ)^2)^(p^2)) ≤ (d:ℝ)*ε^(p^2) := by
  have hp := (Fact.out : p.Prime).pos
  have hl : 1 ≤ 2*(d:ℝ)*(((p^2:ℕ):ℝ)^2*ε)^(p^2) :=
    le_of_not_gt fun hs => hd (plane_grid_dvd hpm he hf hs)
  rw [div_le_iff₀ (by positivity)]
  rw [mul_pow] at hl
  convert hl using 1
  ring

theorem plane_missing_bounds (hm : 2 ≤ m) (hL : 0 < L) (hpm : p ∣ m)
    (hr : ¬ Nat.gcd (p^2) L ∣ r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ)*ε^(p^2) ∧
      (classMinimum (fun i j : PrimePlane p => i+j) m L r ε:ℝ)*ε^(p^2) ≤ b := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨C,hC,h⟩ := record_class_full (0 : PrimePlane p) (addition_reach _)
    (addition_exact _) hm hL
  rw [plane_card] at h
  refine ⟨1/(2*(((p^2:ℕ):ℝ)^2)^(p^2)),C*L,by positivity,by positivity,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hc,hb⟩ := h ε he (by linarith)
  obtain ⟨hf',hr'⟩ := class_minimum_spec (0 : PrimePlane p) (addition_reach _)
    (addition_exact _) hm hL r he
  exact ⟨plane_grid_lower hpm he hf' (fun hd =>
    hr ((hr'.dvd_iff (Nat.gcd_dvd_right _ _)).mp ((Nat.gcd_dvd_left _ _).trans hd))),
    class_lift_bound hL he hf (by rw [hc.gcd_eq_one]; exact one_dvd _) hb⟩

/-- The unrestricted minimum acquires the full square even when p divides m only once. -/
theorem plane_minimum_divisibility (hm : 2 ≤ m) (hpm : p ∣ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p^2 ∣ mergeMinimum (fun i j : PrimePlane p => i+j) m ε false := by
  have hn : 2 ≤ Fintype.card (PrimePlane p) := by rw [plane_card]; exact plane_size
  obtain ⟨_,C,_,_,hb⟩ := record_denominator_bounds (0 : PrimePlane p) _
    (addition_reach _) (addition_exact _) hn hm false
  have hp := (Fact.out : p.Prime).pos
  have hlim : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    have hε : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hε.const_mul C
  have ha : 0 < 1/(2*(((p^2:ℕ):ℝ)^2)^(p^2)) := by positivity
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3),
    hlim.eventually (gt_mem_nhds ha)] with ε he hε
  have hu := (hb ε he.1 he.2).2
  simp only [plane_card,show recordExponent (p^2) m false = p^2-1 by simp [recordExponent]] at hu
  have hx := mul_le_mul_of_nonneg_right hu he.1.le
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by positivity : 0 < p^2)] at hx
  have hf := (merge_minimum_spec (0 : PrimePlane p) _ (addition_reach _)
    (addition_exact _) hm he.1 false).1
  by_contra hd
  exact (not_le.mpr hε) ((plane_grid_lower hpm he.1 hf hd).trans hx)

end TongWorld.ArithmeticCuts
