import TongWorld.ResidueGrowth
import TongWorld.ResidueCP

/-! # Fixed integral errors attain the spacing exponent in every residue class -/

namespace TongWorld.ArithmeticCuts

/-- Dividing the lift by d gives a feasible grid when the error
numerator has Frobenius norm at most d times the tolerance. -/
theorem residue_spacing_feasible {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    {m R d : ℕ} (hd : 0 < d)
    (F : I → I → I → ℤ)
    (h : ResidueCP (m*d) R (fun i j k => (d:ℤ)*(if i+j=k then 1 else 0) - F i j k))
    {ε : ℝ} (he : (∑ i, ∑ j, ∑ k, (F i j k:ℝ)^2) ≤ (d:ℝ)^2 * ε^2) :
    MultiFeasible (fun i j : I => i+j) m R d ε := by
  obtain ⟨a,b,c,U,hu,hU⟩ := h
  choose G hG using fun i j k => (hU i j k).dvd
  have hs (i j k : I) : ∑ l, a l i*b l j*(c l k/(d:ℝ)) = (U i j k:ℝ)/d := by
    simp only [← mul_div_assoc,← Finset.sum_div,hu]
  have hd' : (d:ℝ) ≠ 0 := by positivity
  refine ⟨hd,a,b,fun l k => c l k / d,U,G,fun i j k => (F i j k:ℝ)/d,hs,?_,?_⟩
  · intro i j k
    have hg := congrArg (Int.cast : ℤ → ℝ) (hG i j k)
    push_cast at hg
    rw [hs]
    apply mul_right_cancel₀ hd'
    rw [add_mul,add_mul,div_mul_cancel₀ _ hd',div_mul_cancel₀ _ hd']
    split_ifs at hg ⊢ <;> linear_combination -hg
  · simp only [div_pow,← Finset.sum_div]
    have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg ε) (one_le_pow₀ hn))
    rw [div_le_iff₀ (by positivity),mul_comm (ε^2)]
    exact he

/-- A single bounded error numerator works for all classes. Choose
d = 1 + m M t^R, so the later lift to r modulo M is always possible. -/
theorem residue_spacing {n m R M r : ℕ} [NeZero n] (hm : 2 ≤ m) (hr : 0 < R)
    (hR : R < n) (hM : 0 < M)
    (h : ∃ F : ZMod n → ZMod n → ZMod n → ℤ, ∀ d : ℕ, 0 < d → d ≡ 1 [MOD m] →
      ResidueCP (m*d) R (fun i j k => (d:ℤ)*(if i+j=k then 1 else 0) - F i j k)) :
    ClassGrowth n m R M r R := by
  refine class_growth_bounds hm hr hR hM hr ?_ ?_
  · intro d ε he _ hf
    have hn := hr.trans hR
    have hs := multi_spacing hm he (by rwa [ZMod.card]) hf
    rw [ZMod.card,div_le_iff₀ (by positivity)] at hs
    rw [← mul_pow,mul_comm (n:ℝ),← mul_assoc]
    exact one_le_pow₀ hs
  obtain ⟨F,hF⟩ := h
  let S := ∑ i, ∑ j, ∑ k, (F i j k:ℝ)^2
  let B := max 1 (Real.sqrt S)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨1 + m*M,B,hB,fun t ht => ?_⟩
  let d := 1 + m*M*t^R
  have hd : 0 < d := by unfold d; positivity
  have hmod : d ≡ 1 [MOD m] := by
    unfold d
    rw [Nat.mul_assoc]
    simpa only [Nat.add_zero] using Nat.ModEq.add_left 1 (dvd_mul_right m (M*t^R)).modEq_zero_nat
  have hc : Nat.Coprime d M := by
    unfold d
    rw [mul_comm m M,mul_assoc,Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  refine ⟨d,?_,residue_spacing_feasible hd F (hF d hd hmod) ?_,hc.gcd_eq_one ▸ one_dvd r⟩
  · unfold d
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.one_le_pow _ _ ht) _
  · have hlo : t^R ≤ d := (Nat.le_mul_of_pos_left _ (by positivity : 0 < m*M)).trans
      (Nat.le_add_left _ _)
    have hl : B ≤ (d:ℝ) * (B/(t:ℝ)^R) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm B]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) (zero_le_one.trans hB)
    change S ≤ _
    rw [← mul_pow,← Real.sq_sqrt (show 0 ≤ S by unfold S; positivity)]
    exact pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans hl) 2

end TongWorld.ArithmeticCuts
