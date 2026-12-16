import TongWorld.PowerLayer
import TongWorld.PowerBinomial
import TongWorld.PowerSplit

/-! # Reduction of translated factors and the initial range of widths -/

namespace TongWorld.ArithmeticCuts
open Polynomial

/-- Each monic factor of a translated prime-power period reduces to a pure power of X. -/
theorem ram_pure {p a b : ℕ} (hp : p.Prime) (hb : 0 < b) (A B : ℤ[X])
    (ha : A.Monic) (hB : B.Monic) (hd : A.natDegree + B.natDegree = p^a)
    (he : C ((p:ℤ)^b) ∣ A*B - ramPeriod (p^a)) :
    B.map (Int.castRingHom (ZMod p)) = X^B.natDegree := by
  letI : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  obtain ⟨T,hT⟩ := he
  have hφ : φ ((p:ℤ)^b) = 0 := by simp [φ,hb.ne']
  have hm : A.map φ * B.map φ = X^(p^a) * 1 := by
    have hh := congrArg (Polynomial.map φ) hT
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,map_C,hφ,C_0,zero_mul] at hh
    rw [mul_one,sub_eq_zero.mp hh]
    exact ramPeriod_map hp a
  obtain ⟨i,j,U,V,hi,hj,hij,_,hBV,_⟩ :=
    power_split_factors _ _ _ (ha.map φ).ne_zero (hB.map φ).ne_zero hm
  rw [ha.natDegree_map φ] at hi
  rw [hB.natDegree_map φ] at hj
  have heq : j = B.natDegree := by omega
  subst j
  change B.map φ = X^B.natDegree
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_X_pow B.natDegree) (hB.map φ)
    ⟨V,hBV⟩ (by rw [hB.natDegree_map φ,natDegree_X_pow])

/-- The low binomial coefficients vanish modulo p^b through degree p^a - 1.
Division by X^s therefore constructs the complementary monic factor at every such width. -/
theorem ram_linear {p a b s : ℕ} (hp : p.Prime) (hb : 0 < b) (hs : s ≤ p^a) :
    ∃ A : ℤ[X], A.Monic ∧ A.natDegree = p^(a+(b-1))-s ∧
      C ((p:ℤ)^b) ∣ A*X^s - ramPeriod (p^(a+(b-1))) := by
  let N := p^(a+(b-1))
  have hN : 0 < N := pow_pos hp.pos _
  have hNs : s ≤ N := hs.trans (Nat.pow_le_pow_right hp.pos (Nat.le_add_right _ _))
  let A := ramPeriod N /ₘ X^s
  have hd : A.natDegree = N-s := by
    unfold A
    rw [natDegree_divByMonic _ (monic_X_pow s),
      ramPeriod_natDegree hN,natDegree_X_pow]
  have hhigh {i : ℕ} (hi : s ≤ i) : (A*X^s - ramPeriod N).coeff i = 0 := by
    have hz : (ramPeriod N %ₘ X^s).coeff i = 0 := by
      apply coeff_eq_zero_of_degree_lt
      apply (degree_modByMonic_lt _ (monic_X_pow s)).trans_le
      rw [degree_X_pow]
      exact WithBot.coe_le_coe.mpr hi
    rw [modByMonic_eq_sub_mul_div _ (monic_X_pow s),mul_comm (X^s)] at hz
    rw [← neg_sub,coeff_neg,hz,neg_zero]
  refine ⟨A,?_,hd,(C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_⟩
  · have htop := hhigh hNs
    rw [coeff_sub,coeff_mul_X_pow',if_pos hNs] at htop
    change A.coeff A.natDegree = 1
    rw [hd,sub_eq_zero.mp htop]
    simpa only [ramPeriod_natDegree hN] using (ramPeriod_monic hN).coeff_natDegree
  · by_cases hi : s ≤ i
    · rw [hhigh hi]
      exact dvd_zero _
    rw [coeff_sub,coeff_mul_X_pow',if_neg hi,zero_sub,dvd_neg,ramPeriod,coeff_sub,
      coeff_X_add_one_pow]
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simp
    simp only [coeff_one,if_neg hi'.ne',sub_zero]
    have hdiv := power_coeff_low_general (b:=b-1) hp hi' ((lt_of_not_ge hi).trans_le hs)
    rw [Nat.sub_add_cancel hb] at hdiv
    exact_mod_cast hdiv

end TongWorld.ArithmeticCuts
