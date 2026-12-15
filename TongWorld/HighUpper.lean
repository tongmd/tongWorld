import TongWorld.HighLift
import TongWorld.HighRound
import TongWorld.KoszulError
import TongWorld.ResidueSpacing

/-! # A denominator bound from two top coefficients of unequal lengths -/

namespace TongWorld.ArithmeticCuts

variable {n p e R l M : ℕ} [NeZero n]

private theorem high_mass {d t : ℕ} {K B : ℝ} (hK : 0 < K) (hB : 1 ≤ B)
    (F : ZMod n → ZMod n → ZMod n → ℤ)
    (hF : ∀ i j k, |(F i j k:ℝ)| ≤ K*((d:ℝ)*B/(t:ℝ)^R)) :
    (∑ i, ∑ j, ∑ k, (F i j k:ℝ)^2) ≤
      (d:ℝ)^2 * (max 1 (Real.sqrt ((n:ℝ)^3)*K*B) / (t:ℝ)^R)^2 := by
  let u := K*((d:ℝ)*B/(t:ℝ)^R)
  have hB' : 0 < B := one_pos.trans_le hB
  calc
    _ ≤ ∑ _i : ZMod n, ∑ _j : ZMod n, ∑ _k : ZMod n, u^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hF i j k) 2
    _ = (n:ℝ)^3*u^2 := by simp [ZMod.card]; ring
    _ = (d:ℝ)^2 * (Real.sqrt ((n:ℝ)^3)*K*B / (t:ℝ)^R)^2 := by
      unfold u
      simp only [div_pow,mul_pow,Real.sq_sqrt (show 0 ≤ (n:ℝ)^3 by positivity)]
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- On a prime-power cycle the signed split gives a uniform upper
bound in every denominator class, including the classes prime to p. -/
theorem high_upper (hp : p.Prime) (hn : n = p^e) (hr : 0 < R)
    (hR : R ≤ l) (hl : l < n) (hs : 4*n ≤ 2*R+3*l+2) (hM : 0 < M) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (multiMinimum (fun i j : ZMod n => i+j) p R M r ε:ℝ)^R * ε^l ≤ B := by
  obtain ⟨A,B,C,X,Y,Z,h⟩ := high_power_split hp hn hr hR hl hs
  obtain ⟨K,hK,hK'⟩ := koszul_error_constant X Y Z
  obtain ⟨C₀,B₀,hB,hround⟩ := high_round hp hM hr hR hl
  refine class_growth_upper hr hM ⟨C₀,max 1 (Real.sqrt ((n:ℝ)^3)*K*B₀),le_max_left _ _,
    fun t ht => ?_⟩
  obtain ⟨d,f,hd,hc,hle,hb,hf,hrec⟩ := hround t ht
  obtain ⟨hcp,hcM⟩ := Nat.coprime_mul_iff_right.mp hc
  refine ⟨d,hle,residue_spacing_feasible hd _
    (high_power_lift hr hp.pos hd hcp.symm A B C X Y Z h f hf hrec) ?_,
    hcM.gcd_eq_one ▸ one_dvd r⟩
  have hB' : 0 < B₀ := one_pos.trans_le hB
  exact high_mass hK hB _ (hK' _ _ (by positivity) hb)

end TongWorld.ArithmeticCuts
