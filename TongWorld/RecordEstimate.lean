import TongWorld.RecordOrbit

/-! # Uniform product and reciprocal estimates on the character group -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {I : Type*} [AddCommGroup I] [Fintype I]

/-- The characters whose factors grow with the parameter. -/
noncomputable def activeCharacters (w : I → ℤ) : Finset (AddChar I ℂ) :=
  Finset.univ.filter fun χ => recordEigen w χ ≠ 0

private theorem reciprocal_bound (z : ℂ) (hz : z ≠ 0) (t : ℕ)
    (ht : 2 / ‖z‖ ≤ (t:ℝ)) :
    1 / ‖1 + (t:ℂ)*z‖ ≤ (2 / ‖z‖) / (t:ℝ) := by
  have hz' := norm_pos_iff.mpr hz
  have ht' : 2 ≤ (t:ℝ)*‖z‖ := (div_le_iff₀ hz').mp ht
  have htri : (t:ℝ)*‖z‖ ≤ ‖1 + (t:ℂ)*z‖ + 1 := by
    simpa only [add_sub_cancel_left, norm_one, norm_mul, Complex.norm_natCast] using
      norm_sub_le (1 + (t:ℂ)*z) 1
  have hpos : 0 < ‖1 + (t:ℂ)*z‖ := by linarith only [htri,ht']
  have ht0 : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) ht
  rw [div_div, div_le_div_iff₀ hpos (by positivity)]
  linarith only [htri,ht']

/-- The product grows with the number of active characters. After the
constant terms are removed, the reciprocal sum decays uniformly in i. -/
theorem record_estimate (w : I → ℤ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ, C ≤ (t:ℝ) →
      ‖∏ χ : AddChar I ℂ, (1+(t:ℂ)*recordEigen w χ)‖ ≤ (C*t)^(activeCharacters w).card ∧
      ∀ i : I, ‖(∑ χ : AddChar I ℂ, χ i / (1+(t:ℂ)*recordEigen w χ)) -
        (∑ χ ∈ (activeCharacters w)ᶜ, χ i)‖ ≤ C/t := by
  let S := activeCharacters w
  let M := ∑ χ ∈ S, ‖recordEigen w χ‖
  let L := ∑ χ ∈ S, 2 / ‖recordEigen w χ‖
  let C := 1 + M + L
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  have hC : 1 ≤ C := by unfold C; linarith only [hM,hL]
  have hLC : L ≤ C := by unfold C; linarith only [hM]
  refine ⟨C,hC,?_⟩
  intro t ht
  have ht1 := hC.trans ht
  let f (χ : AddChar I ℂ) := 1+(t:ℂ)*recordEigen w χ
  have hoff (χ : AddChar I ℂ) (hχ : χ ∈ Sᶜ) : f χ = 1 := by
    have hz : recordEigen w χ = 0 := by simpa [S, activeCharacters] using hχ
    simp [f,hz]
  constructor
  · have hprod : (∏ χ : AddChar I ℂ, f χ) = ∏ χ ∈ S, f χ := by
      rw [← Finset.prod_mul_prod_compl S f, Finset.prod_eq_one hoff, mul_one]
    rw [hprod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun χ hχ => ?_
    have hm : ‖recordEigen w χ‖ ≤ M :=
      Finset.single_le_sum (f := fun ψ => ‖recordEigen w ψ‖) (fun _ _ => norm_nonneg _) hχ
    have h : 1 + ‖recordEigen w χ‖ ≤ C := by unfold C; linarith only [hL,hm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_natCast]
    linarith only [ht1, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg t)]
  intro i
  have hsum : (∑ χ ∈ Sᶜ, χ i / f χ) = ∑ χ ∈ Sᶜ, χ i := by
    exact Finset.sum_congr rfl fun χ hχ => by rw [hoff χ hχ, div_one]
  rw [← Finset.sum_add_sum_compl S (fun χ => χ i / f χ), hsum, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans (le_trans ?_ (div_le_div_of_nonneg_right hLC (Nat.cast_nonneg t)))
  unfold L
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun χ hχ => ?_
  have hz : recordEigen w χ ≠ 0 := (Finset.mem_filter.mp hχ).2
  have hle : 2 / ‖recordEigen w χ‖ ≤ L :=
    Finset.single_le_sum (f := fun ψ => 2 / ‖recordEigen w ψ‖) (fun _ _ => by positivity) hχ
  rw [norm_div, AddChar.norm_apply]
  exact reciprocal_bound _ hz t (hle.trans (hLC.trans ht))

/-- A simple zero at the trivial character leaves the constant term one. -/
theorem estimate_zero (w : I → ℤ) (hw : Function.Injective (recordEigen w))
    (h0 : recordEigen w 0 = 0) :
    (activeCharacters w).card = Fintype.card I - 1 ∧
      ∀ i : I, (∑ χ ∈ (activeCharacters w)ᶜ, χ i) = 1 := by
  have hs : activeCharacters w = Finset.univ.erase 0 := by
    ext χ
    have he : recordEigen w χ = 0 ↔ χ = 0 := by rw [← h0, hw.eq_iff]
    simp [activeCharacters, he]
  rw [hs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    AddChar.card_eq, Finset.compl_erase]
  simp

/-- With no zero eigenvalue every factor contributes to the degree. -/
theorem estimate_full (w : I → ℤ) (hw : ∀ χ, recordEigen w χ ≠ 0) :
    (activeCharacters w).card = Fintype.card I ∧
      ∀ i : I, (∑ χ ∈ (activeCharacters w)ᶜ, χ i) = 0 := by
  have hs : activeCharacters w = Finset.univ := by ext χ; simp [activeCharacters,hw]
  simp [hs]

end TongWorld.ArithmeticCuts
