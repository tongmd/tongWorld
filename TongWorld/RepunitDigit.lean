import TongWorld.CyclicPrecision

/-! # Reduction of powers modulo a cyclic repunit denominator -/

namespace TongWorld.ArithmeticCuts

/-- The integer with N consecutive unit digits in base B. -/
def cyclicRepunit (N B : ℕ) := ∑ r ∈ Finset.range N, B^r

variable {N B m : ℕ}

theorem cyclic_repunit_pos (hN : 0 < N) : 0 < cyclicRepunit N B := by
  unfold cyclicRepunit
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,Finset.mem_range.mpr hN,by simp⟩

theorem cyclic_repunit_coprime (hN : 0 < N) (hmB : B ≡ 1 [MOD m])
    (hcop : Nat.Coprime N m) : Nat.Coprime (cyclicRepunit N B) m := by
  have hmod : cyclicRepunit N B ≡ N [MOD m] := by
    clear hcop
    induction N, hN using Nat.le_induction with
    | base => simp [cyclicRepunit, Nat.ModEq]
    | succ n _ ih =>
      unfold cyclicRepunit at *
      rw [Finset.sum_range_succ]
      simpa only [one_pow] using ih.add (hmB.pow n)
  exact hmod.gcd_eq.trans hcop

/-- One period of the exponent contributes a multiple of m after
division by the repunit. This includes the constant digit. -/
theorem repunit_digit (hN : 0 < N) (hmB : B ≡ 1 [MOD m]) (p : ℕ) :
    ∃ g : ℤ, (B:ℝ)^p / (cyclicRepunit N B:ℝ) + (m:ℝ)*g =
      (B:ℝ)^(p%N) / (cyclicRepunit N B:ℝ) := by
  have hturn : 1 ≡ B^N [MOD m * cyclicRepunit N B] := by
    apply Nat.modEq_iff_dvd.mpr
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_one, ← mul_geom_sum]
    simp only [cyclicRepunit, Nat.cast_sum, Nat.cast_pow]
    exact mul_dvd_mul (by simpa using Nat.modEq_iff_dvd.mp hmB.symm) (dvd_refl _)
  have hpow : B^(p%N) ≡ B^p [MOD m * cyclicRepunit N B] := by
    simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using
      (hturn.pow (p/N)).mul_left (B^(p%N))
  obtain ⟨g,hg⟩ := Nat.modEq_iff_dvd.mp hpow.symm
  have hgr : (B:ℝ)^(p%N) - (B:ℝ)^p = (m:ℝ)*cyclicRepunit N B*g := by exact_mod_cast hg
  have hd : 0 < (cyclicRepunit N B:ℝ) := by exact_mod_cast cyclic_repunit_pos hN
  refine ⟨g,?_⟩
  field_simp
  linarith only [hgr]

theorem repunit_le (hN : 0 < N) (hB : 2 ≤ B) :
    cyclicRepunit N B ≤ N*B^(N-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  unfold cyclicRepunit
  calc
    _ ≤ ∑ _r ∈ Finset.range (n+1), B^n := by
      refine Finset.sum_le_sum fun r hr => ?_
      exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
    _ = _ := by simp

end TongWorld.ArithmeticCuts
