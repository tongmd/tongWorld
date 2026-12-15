import TongWorld.TriVolume

/-! # Ordinary minors and Koszul minors at the same tolerance -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix

variable {n p m d R : ℕ} [Fact p.Prime] {δ : ℝ} {A F H : Table n ℤ}

private theorem cp_flat_rank (h : CP R A) :
    ((flat A).map (Int.castRingHom ℝ)).rank ≤ R := by
  obtain ⟨a,b,c,ha⟩ := h
  exact flat_cp_rank Nat.one_pos a b c A (by simp [ha])

/-- A k-row minor of the error can only survive below the corresponding
volume threshold if the rank budget on the lift is exceeded. -/
theorem flat_grid (hm : 0 < m) (hd : 0 < d) (hδ : 0 ≤ δ)
    (ha : CP R A) (hf : Grid d δ A H F)
    (hlt : (d:ℝ)^R * ((m:ℝ)*δ)^m < 1) :
    (flat (reduce p A)).rank ≤ R ∧ (flat (reduce p F)).rank < m := by
  have hr := cp_flat_rank ha
  refine ⟨(flat_rank_mod (p:=p) Fact.out (flat A)).trans hr,?_⟩
  by_contra! hbig
  obtain ⟨r,t,hdet⟩ := flat_minor_of_le ((flat F).map (Int.castRingHom (ZMod p))) hbig
  have hsub : (flat F).submatrix r t =
      (d:ℤ) • (flat H).submatrix r t - (flat A).submatrix r t := by
    ext i j
    exact hf.1 (r i) (t j).1 (t j).2
  have hs : Real.sqrt (m:ℝ) ≤ m := Real.sqrt_le_iff.mpr
    ⟨by positivity,le_self_pow₀ (by exact_mod_cast hm) (by decide)⟩
  have hzero : ((flat F).submatrix r t).det = 0 := by
    refine singular_grid_sqrt (by rw [Fintype.card_fin]; omega) hd hδ _ _ _ hsub
      ((rank_selection_le ((flat A).map (Int.castRingHom ℝ)) r t).trans hr)
      (fun i j => hf.2 (r i) (t j).1 (t j).2) ?_
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs hδ) _)
      (by positivity)) hlt
  apply hdet
  change ((Int.castRingHom (ZMod p)).mapMatrix ((flat F).submatrix r t)).det = 0
  rw [← RingHom.map_det,hzero,map_zero]

/-- If the two residues add to the eighth coefficient, rank five forces
the seventh power of the entry bound in the volume inequality. -/
theorem eight_grid {A H F : Table 8 ℤ} {C : ℝ} (hd : 0 < d)
    (hδ : 0 ≤ δ) (hC : 1 ≤ C) (hc : Uniform 8 p C)
    (ha : CP 5 A) (hf : Grid d δ A H F) (ht : Splits (reduce p A) (reduce p F)) :
    1 ≤ (d:ℝ)^5 * (14*(C*δ))^7 := by
  by_contra! hlt
  have hflat : (d:ℝ)^5 * ((7:ℕ)*δ)^7 < 1 := by
    have hle : (7:ℕ)*δ ≤ 14*(C*δ) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hδ
      norm_num
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) hle _) (by positivity)) hlt
  have hvol : (d:ℝ)^5 * (((2*7:ℕ):ℝ)*(C*δ))^7 < 1 := by norm_num; exact hlt
  obtain ⟨ha₁,hf₁⟩ := flat_grid (p:=p) (m:=7) (by decide) hd hδ ha hf hflat
  obtain ⟨ha₂,hf₂⟩ := flat_grid (p:=p) (m:=7) (by decide) hd hδ ha.turn hf.turn hflat
  obtain ⟨ha₃,hf₃⟩ := flat_grid (p:=p) (m:=7) (by decide) hd hδ ha.turn.turn hf.turn.turn hflat
  rcases eight_detect ht ha₁ (Nat.le_of_lt_succ hf₁) ha₂ (Nat.le_of_lt_succ hf₂)
    ha₃ (Nat.le_of_lt_succ hf₃) with h|h|h|h
  · exact no_cp_minor (m:=6) ha (by decide) h
  · exact no_error_minor (m:=7) (by decide) hd hδ hC hc ha hf hvol h
  · exact no_error_minor (m:=7) (by decide) hd hδ hC hc ha.turn hf.turn hvol h
  · exact no_error_minor (m:=7) (by decide) hd hδ hC hc ha.turn.turn hf.turn.turn hvol h

end TongWorld.ArithmeticCuts.TriCut
