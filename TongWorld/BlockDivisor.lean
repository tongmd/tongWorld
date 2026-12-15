import TongWorld.BlockGrowth
import TongWorld.DeficitExponent
import TongWorld.MultiScale

/-! # Complementary divisor ranks in prescribed denominator classes -/

namespace TongWorld.ArithmeticCuts

/-- For a group of order s n and rank at least s(n−1), the part of n
coprime to m can be removed before imposing the denominator class.
The fixed multiplier used to remove it only rescales the tolerance. -/
theorem block_divisor_growth (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {s n R m M r : ℕ} (hs : 0 < s) (hn : 2 ≤ n) (hN : Fintype.card I = s*n)
    (hR : Fintype.card I-s ≤ R) (hl : R < Fintype.card I) (hm : 2 ≤ m) (hM : 0 < M)
    (hc : Nat.gcd (supportedOrder n m) M ∣ r) : SpacingGrowth I m R M r := by
  have hs' : s < Fintype.card I := by
    rw [hN]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hn hs
  have hr : 0 < R := by omega
  have hn' : 0 < n := by omega
  obtain ⟨u,hu,hcop⟩ := supported_order_split hn' (by omega : 0 < m)
  have hp : 0 < u := Nat.pos_of_mul_pos_right (hu ▸ hn')
  obtain ⟨c,hc',huc,hcm⟩ := strip_multiplier hm hcop
  have hpos : (0:ℝ) < c := by positivity
  let D := multiMinimum (fun i j : I => i+j) m R M r
  let A := (n:ℝ) + m*n^2*M
  let C := (M:ℝ) * (Real.sqrt n * c + A)
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := by unfold C; positivity
  have hb (ε : ℝ) (he : 0 < ε) (hε : ε ≤ 1) :
      1/(Fintype.card I:ℝ) ≤ (D ε:ℝ)*ε ∧ (D ε:ℝ)*ε ≤ C := by
    refine ⟨multi_spacing hm he hl (multi_minimum_spec I hr hm hM r he).1,?_⟩
    obtain ⟨q,hlo,hhi⟩ := deficit_scale hm hn hM (div_pos he hpos)
    let t := 1+m*n*(M*q)
    let d := supportedOrder n m * t
    have hd : n*t = u*d := by unfold d; rw [← mul_assoc,← hu]
    have hf : MultiFeasible (fun i j : I => i+j) m R (n*t) (ε/(c:ℝ)) :=
      multi_promote hR (deficit_grid I hs hn hN hm (M*q) hlo)
    rw [hd] at hf
    have hmod : d ≡ supportedOrder n m [MOD M] := by
      have hz : m*n*(M*q) ≡ 0 [MOD M] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right M q) _)
      simpa only [add_zero,mul_one] using ((Nat.ModEq.refl 1).add hz).mul_left (supportedOrder n m)
    obtain ⟨v,hv,hres,hle⟩ := multi_class_lift hM (multi_strip hc' huc hcm hf)
      (show Nat.gcd d M ∣ r by rw [hmod.gcd_eq]; exact hc)
    have hmin : D ε ≤ v := Nat.sInf_le
      (s := {w | MultiFeasible (fun i j : I => i+j) m R w ε ∧ w ≡ r [MOD M]}) ⟨hv,hres⟩
    have hdn : d ≤ n*t := hd.symm ▸ Nat.le_mul_of_pos_left d hp
    have hupp := mul_le_mul_of_nonneg_right hhi hpos.le
    rw [add_mul,mul_assoc _ (ε/(c:ℝ)),mul_assoc _ (ε/(c:ℝ)),div_mul_cancel₀ _ hpos.ne'] at hupp
    calc
      _ ≤ ((↑(n*t:ℕ):ℝ)*M)*ε := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hmin.trans (hle.trans (Nat.mul_le_mul_right M hdn))) he.le
      _ = (M:ℝ) * ((↑(n*t:ℕ):ℝ)*ε) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left
        (hupp.trans (add_le_add_left (mul_le_of_le_one_right hA.le hε) _)) (Nat.cast_nonneg M)
  refine ⟨⟨C,hC,hb⟩,?_⟩
  have hp' : 0 < 1/(Fintype.card I:ℝ) := by positivity
  simpa only [Nat.cast_one] using denominator_exponent (D := D) (k := 1) hp' hC
    (fun ε he hu => by simpa only [pow_one] using hb ε he (by linarith))

end TongWorld.ArithmeticCuts
