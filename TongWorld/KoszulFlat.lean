import TongWorld.FlatCut

/-! # Rank bounds after a fixed integral coordinate change -/

namespace TongWorld.ArithmeticCuts

variable {n p d : ℕ} [Fact p.Prime] {δ : ℝ}

theorem koszul_flat {R : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hδ : 0 < δ)
    (A H F : Fin n → Fin n → Fin n → ℤ) (a b c : Fin R → Fin n → ℝ)
    (ha : ∀ i j k, (A i j k : ℝ) = ∑ r, a r i * b r j * c r k)
    (hf : ∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k)
    (he : ∀ i j k, |(F i j k : ℝ)| ≤ (d:ℝ)*δ)
    (hlt : (d:ℝ)^R * ((2*(n:ℝ))*δ)^n < 1) :
    (Matrix.of fun i (jk : Fin n × Fin n) => (A i jk.1 jk.2 : ZMod p)).rank ≤ R ∧
    (Matrix.of fun i (jk : Fin n × Fin n) => (F i jk.1 jk.2 : ZMod p)).rank < n := by
  let U := Matrix.of fun i (x : Fin n × Fin n) => A i x.1 x.2
  let V := Matrix.of fun i (x : Fin n × Fin n) => F i x.1 x.2
  have hr : (U.map (Int.castRingHom ℝ)).rank ≤ R :=
    flat_cp_rank Nat.one_pos a b c A (by simp [ha])
  refine ⟨(flat_rank_mod (p := p) Fact.out U).trans hr,?_⟩
  by_contra! hbig
  obtain ⟨r,t,hdet⟩ := flat_minor_of_le (V.map (Int.castRingHom (ZMod p))) hbig
  let H' := Matrix.of fun i j => H (r i) (t j).1 (t j).2
  have hsub : V.submatrix r t = (d:ℤ) • H' - U.submatrix r t := by
    ext i j
    exact hf (r i) (t j).1 (t j).2
  have hs : Real.sqrt (n:ℝ) ≤ 2*n := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hsq : Real.sqrt (n:ℝ) ≤ n :=
      Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hn' (by decide)⟩
    linarith
  have hzero : (V.submatrix r t).det = 0 := by
    refine singular_grid_sqrt (by rw [Fintype.card_fin]; omega) hd hδ.le _ _ _ hsub
      ((rank_selection_le (U.map (Int.castRingHom ℝ)) r t).trans hr)
      (fun i j => he (r i) (t j).1 (t j).2) ?_
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs hδ.le) _) (by positivity)) hlt
  apply hdet
  change ((Int.castRingHom (ZMod p)).mapMatrix (V.submatrix r t)).det = 0
  rw [← RingHom.map_det, hzero, map_zero]

end TongWorld.ArithmeticCuts
