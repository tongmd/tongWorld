import TongWorld.CapacityMinimum

/-! # A composite modulus where coprimality raises the minimum -/

namespace TongWorld.ArithmeticCuts

private theorem ten_scale : (1 / Real.sqrt 6)^2 * (Fintype.card (Fin 3):ℝ) = 1/2 := by
  rw [div_pow,Real.sq_sqrt (by norm_num),Fintype.card_fin]
  norm_num

private theorem ten_cover (c : Fin 3 → ℕ) (b : ℕ) :
    (Finset.univ.filter fun i => ¬ b ∣ c i).card ≤ 2 ↔ ∃ i, b ∣ c i := by
  constructor
  · intro h
    by_contra! hn
    simp [hn] at h
  · rintro ⟨i,hi⟩
    have hs : (Finset.univ.filter fun j => ¬ b ∣ c j) ⊂ Finset.univ :=
      ⟨Finset.subset_univ _,fun he => (Finset.mem_filter.mp (he (Finset.mem_univ i))).2 hi⟩
    have hh := Finset.card_lt_card hs
    rw [Finset.card_univ,Fintype.card_fin] at hh
    omega

private theorem ten_six : CapacityTest (Fin 3) 2 10 6 (1 / Real.sqrt 6) := by
  refine ⟨![4,6,5],by decide,?_,?_⟩
  · intro b hb h
    apply (ten_cover _ _).mpr
    change b ∣ 4 * (3 * 5) at h
    rcases ((by decide : Nat.Coprime 4 (3 * 5)).isPrimePow_dvd_mul hb).mp h with h|h
    · exact ⟨0,h⟩
    rcases ((by decide : Nat.Coprime 3 5).isPrimePow_dvd_mul hb).mp h with h|h
    · exact ⟨1,h.trans (by decide : 3 ∣ 6)⟩
    · exact ⟨2,h⟩
  · rw [ten_scale,Fin.sum_univ_three]
    norm_num [show (![4,6,5] : Fin 3 → ℕ) 2 = 5 from rfl]

private theorem ten_seven : CapacityTest (Fin 3) 2 10 7 (1 / Real.sqrt 6) := by
  refine ⟨![6,5,7],by decide,?_,?_⟩
  · intro b hb h
    apply (ten_cover _ _).mpr
    change b ∣ 2 * (5 * 7) at h
    rcases ((by decide : Nat.Coprime 2 (5 * 7)).isPrimePow_dvd_mul hb).mp h with h|h
    · exact ⟨0,h.trans (by decide : 2 ∣ 6)⟩
    rcases ((by decide : Nat.Coprime 5 7).isPrimePow_dvd_mul hb).mp h with h|h
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rw [ten_scale,Fin.sum_univ_three]
    norm_num [show (![6,5,7] : Fin 3 → ℕ) 2 = 7 from rfl]

private theorem ten_lower {d : ℕ} (hd : 0 < d)
    (hf : CapacityTest (Fin 3) 2 10 d (1 / Real.sqrt 6)) : 6 ≤ d := by
  obtain ⟨c,hc,hcap,he⟩ := hf
  rw [ten_scale] at he
  have hit (b : ℕ) (hp : IsPrimePow b) (hb : b ∣ 10*d) : ∃ i, b ∣ c i :=
    (ten_cover _ _).mp (hcap b hp hb)
  have one (i : Fin 3) : ((d:ℝ)-c i)^2 ≤ (d:ℝ)^2*(1/2) :=
    (Finset.single_le_sum (f := fun j => ((d:ℝ)-c j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans he
  have hsmall (b : ℕ) (hp : IsPrimePow b) (hb : b ∣ 10*d) : b < 2*d := by
    obtain ⟨i,hi⟩ := hit b hp hb
    have hci := hc i
    have hh := one i
    have hpos : (0:ℝ) < d := by positivity
    have hne : c i ≠ 0 := by
      intro h
      rw [h,Nat.cast_zero] at hh
      nlinarith
    have hne' : c i ≠ 2*d := by
      intro h
      rw [h,Nat.cast_mul,Nat.cast_ofNat] at hh
      nlinarith
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hi
    omega
  have h5 := hsmall 5 (by decide) (dvd_mul_of_dvd_left (by decide : 5 ∣ 10) d)
  by_contra! hlt
  rcases (show d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl|rfl|rfl
  · obtain ⟨i,hi⟩ := hit 5 (by decide) (by decide)
    obtain ⟨j,hj⟩ := hit 2 (by decide) (by decide)
    have hci := hc i
    have h5i : c i = 5 := by
      have hh := one i
      by_contra h
      rw [show c i = 0 by omega] at hh
      norm_num at hh
    have hne : j ≠ i := by intro h; subst j; omega
    have hj' : 1 ≤ (((3:ℕ):ℝ)-c j)^2 := by
      have hsq : 1 ≤ ((3:ℤ) - c j)^2 := by
        rw [one_le_sq_iff_one_le_abs]
        exact Int.one_le_abs (by omega)
      exact_mod_cast hsq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h5i] at he
    have hs := hj'.trans (Finset.single_le_sum (f := fun k => (((3:ℕ):ℝ)-c k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩))
    norm_num at he hs
    linarith
  · have := hsmall 8 (by decide) (by decide)
    omega
  · have := hsmall 25 ((Nat.prime_five.isPrimePow).pow (by decide : 2 ≠ 0)) (by decide)
    omega

private theorem ten_round : 7 ≤ roundedBudget 10 1 (Fintype.card (Fin 3)) (1 / Real.sqrt 6) false := by
  obtain ⟨hd,he,hr⟩ := roundedBudget_spec (by decide : 2 ≤ 10) (by decide : 0 < 1)
    (by decide : 0 < Fintype.card (Fin 3)) (by positivity : 0 < 1 / Real.sqrt 6) false
  rw [ten_scale] at he
  by_contra! hlo
  simp only [Nat.cast_ofNat,Bool.false_eq_true,false_and,or_false] at hr
  have h1 : roundedBudget 10 1 (Fintype.card (Fin 3)) (1 / Real.sqrt 6) false = 1 := by omega
  rw [h1] at he
  norm_num at he

theorem ten_capacity (restrict : Bool) :
    capacityMinimum (Fin 3) 1 2 10 (1 / Real.sqrt 6) restrict = if restrict then 7 else 6 := by
  let S := {d : ℕ | d = roundedBudget 10 1 (Fintype.card (Fin 3)) (1 / Real.sqrt 6) false ∨
    (0 < d ∧ d ≤ 3*10-2 ∧ (restrict = true → Nat.Coprime d 10) ∧
      CapacityTest (Fin 3) 2 10 d (1 / Real.sqrt 6))}
  have hmem : (if restrict then 7 else 6) ∈ S := by
    cases restrict
    · exact Or.inr ⟨by decide,by decide,by simp,ten_six⟩
    · exact Or.inr ⟨by decide,by decide,fun _ => by decide,ten_seven⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  change _ ≤ sInf S
  rcases (Nat.sInf_mem (show S.Nonempty from ⟨_,hmem⟩)) with h|⟨hd,_,hc,hf⟩
  · rw [h]
    exact le_trans (by split <;> decide) ten_round
  have hlo := ten_lower hd hf
  split
  · rename_i hr
    have hne : sInf S ≠ 6 := by
      intro he
      have hcop := hc hr
      rw [he] at hcop
      exact (by decide : ¬ Nat.Coprime 6 10) hcop
    omega
  · exact hlo

theorem ten_diagonal (restrict : Bool) :
    let T := supportTensor (manyDiagonalWords (Fin 3) (Fin 7))
    tensorMinimum T (CPBound 2) 10 (1 / Real.sqrt 6) restrict = (if restrict then 7 else 6) ∧
      tensorMinimum T (EveryCut 2) 10 (1 / Real.sqrt 6) restrict = (if restrict then 7 else 6) := by
  have h := diagonal_capacity_minimum (I := Fin 3) (J := Fin 7) (s := 1) (R := 2) (m := 10)
    (ε := 1 / Real.sqrt 6) (by decide) (by decide) (by decide) (by decide)
    (by rw [Fintype.card_fin]; unfold sufficientCuts; decide) (by positivity) restrict
  exact ⟨h.1.trans (ten_capacity restrict), h.2.trans (ten_capacity restrict)⟩

end TongWorld.ArithmeticCuts
