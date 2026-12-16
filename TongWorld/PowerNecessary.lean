import TongWorld.PowerPeel
import TongWorld.PowerDigits
import TongWorld.PowerLayer

/-! # Necessary degree budgets for a cover at a prime power -/

namespace TongWorld.ArithmeticCuts
open Polynomial
variable {a b p L R : ℕ}

private theorem ram_total (hp : p.Prime) (hb : 0 < b) (A B G : ℤ[X])
    (hA : A.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hB : B.map (Int.castRingHom (ZMod p)) ≠ 0)
    (he : C ((p:ℤ)^b) ∣ A*B - ramPeriod (p^a)*G) :
    p^a ≤ A.natDegree + B.natDegree := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (A*B - ramPeriod (p^a)*G).map (Int.castRingHom (ZMod p)) = 0 := by
    obtain ⟨U,hU⟩ := (map_dvd C (dvd_pow_self (p:ℤ) hb.ne')).trans he
    rw [hU]
    simp
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,ramPeriod_map hp,sub_eq_zero] at hz
  obtain ⟨i,j,_,_,hi,hj,hh,_⟩ := power_split_factors _ _ _ hA hB hz
  exact hh.trans (Nat.add_le_add (hi.trans natDegree_map_le) (hj.trans natDegree_map_le))

/-- No monicity is needed here. The two reductions must be nonzero.
The multiplier G is unrestricted throughout the descent. -/
theorem ram_necessary (hp : p.Prime) (hb : 0 < b) (A B G : ℤ[X])
    (hA : A.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hB : B.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hL : A.natDegree ≤ L) (hR : B.natDegree ≤ R)
    (he : C ((p:ℤ)^b) ∣ A*B - ramPeriod (p^a)*G) :
    p^a ≤ L + ramCap p a b R := by
  induction a generalizing b L R A B G with
  | zero =>
    have h := ram_total hp hb A B G hA hB he
    rw [pow_zero] at h ⊢
    rw [ramCap]
    omega
  | succ a ih =>
    match b with
    | 0 => omega
    | 1 =>
      have h := ram_total hp hb A B G hA hB he
      rw [ramCap]
      omega
    | b+2 =>
      have hstep : p^a + p^a ≤ p^(a+1) := by
        rw [pow_succ,← Nat.mul_two]
        exact Nat.mul_le_mul_left _ hp.two_le
      let d := p^(a+1)-p^a
      rw [ramPeriod_step, mul_assoc (ramLayer p a)] at he
      rw [ramCap_step hp]
      by_cases h : R < d
      · obtain ⟨hle,Q,hq,hQ,he'⟩ := layer_peel hp (Nat.succ_pos b) A B _ _ hA hB
          (hR.trans_lt h) (ramLayer_monic hp a) (ramLayer_natDegree hp a)
          (ramLayer_map hp a) (ramLayer_coeff_zero p a) he
        exact .inl ⟨hle.trans hL,ih (Nat.succ_pos b) Q B G hQ hB
          (hq.le.trans (Nat.sub_le_sub_right hL _)) hR he'⟩
      right
      refine ⟨le_of_not_gt h,?_⟩
      by_cases h' : p^a ≤ L
      · exact h'.trans (Nat.le_add_right _ _)
      have hsmall : A.natDegree < d := by omega
      rw [mul_comm A B] at he
      obtain ⟨_,Q,hq,hQ,he'⟩ := layer_peel hp (Nat.succ_pos b) B A _ _ hB hA
        hsmall (ramLayer_monic hp a) (ramLayer_natDegree hp a)
        (ramLayer_map hp a) (ramLayer_coeff_zero p a) he
      rw [mul_comm Q A] at he'
      exact ih (Nat.succ_pos b) A Q G hA hQ hL (hq.le.trans (Nat.sub_le_sub_right hR _)) he'

end TongWorld.ArithmeticCuts
