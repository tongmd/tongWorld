import TongWorld.BinaryFirstRoot
import TongWorld.BinaryDefect
import TongWorld.BinaryPell
import TongWorld.BinaryPellGap

/-! # Arithmetic of the exceptions to rounding the leading term alone -/

namespace TongWorld.ArithmeticCuts

variable {m n k x y : ℕ}

/-- Once the reciprocal tolerance is large, an integer test decides
whether the leading threshold misses the exact minimum. -/
theorem binary_miss_iff (hm : 2 ≤ m) (hev : Even m)
    (hn : 2000*m ≤ n) (hn' : 2*m^2 ≤ n) :
    binaryMiss m n ↔ 3*(4*(binaryFirstRoot m n)^2 - 3*n^2) < 4*m^2 := by
  obtain ⟨ha,hr,hb⟩ := (binary_first_root hm n).1
  exact (binary_first_test hm hev hn).trans (binary_defect_iff hm hn' ha hr hb)

/-- At modulus two the only exceptions come from two Pell equations. -/
theorem binary_miss_two (hn : 4000 ≤ n) :
    binaryMiss 2 n ↔ 4*(binaryFirstRoot 2 n)^2 = 3*n^2+1 ∨
      4*(binaryFirstRoot 2 n)^2 = 3*n^2+4 := by
  obtain ⟨ha,hr,hb⟩ := (binary_first_root le_rfl n).1
  exact (binary_first_test le_rfl even_two hn).trans (binary_defect_two (by omega) ha hr hb)

/-- A Pell unit with first coordinate one modulo m puts the uncorrected
root exactly on the rejected level of defect four. -/
theorem binary_pell_miss (hm : 2 ≤ m) (hev : Even m)
    (hn : 2000*m ≤ 2*y) (hn' : 2*m^2 ≤ 2*y) (hxy : x^2 = 3*y^2+1)
    (hx : x ≡ 1 [MOD m]) :
    binaryFirstRoot m (2*y) = x ∧ binaryMiss m (2*y) := by
  have h₁ : 4*x^2 = 3*(2*y)^2+4 := by rw [hxy]; ring
  have hp : 0 < x := Nat.pos_of_ne_zero (by intro h; rw [h] at hxy; simp at hxy)
  have hr : binaryRoot m x := ⟨x,rfl,Int.natCast_modEq_iff.mpr hx⟩
  have hmin := binary_first_root hm (2*y)
  have hle := hmin.2 (show 0 < x ∧ binaryRoot m x ∧ 3*(2*y)^2 ≤ 4*x^2 from ⟨hp,hr,by omega⟩)
  have heq : binaryFirstRoot m (2*y) = x := by
    refine le_antisymm hle (le_of_not_gt (fun hlt => ?_))
    have hlt' := Nat.pow_le_pow_left (show binaryFirstRoot m (2*y)+1 ≤ x from hlt) 2
    have hlow := hmin.1.2.2
    have hpos := hmin.1.1
    nlinarith only [h₁,hlow,hlt',hpos]
  refine ⟨heq,(binary_miss_iff hm hev hn hn').mpr ?_⟩
  rw [heq,h₁,Nat.add_sub_cancel_left]
  have h4 : 4 ≤ m^2 := Nat.pow_le_pow_left hm 2
  omega

/-- There is an exception in every sufficiently high multiplicative
interval of a fixed ratio depending only on m. -/
theorem binary_miss_window (hm : 2 ≤ m) (hev : Even m) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 2000*m ≤ k → 2*m^2 ≤ k →
      ∃ n : ℕ, k < n ∧ n ≤ C*k ∧ binaryMiss m n := by
  obtain ⟨C,hC,h⟩ := binary_pell_window hm
  refine ⟨2*C,by omega,fun k hk hk' => ?_⟩
  obtain ⟨x,y,hy,hu,hxy,hx⟩ := h k (by omega)
  exact ⟨2*y,by omega,by rw [mul_assoc]; omega,
    (binary_pell_miss hm hev (by omega) (by omega) hxy hx).2⟩

theorem binary_miss_gap (hm : 2 ≤ m) (hev : Even m)
    (hn : 2000*m ≤ n) (hn' : 2*m^2 ≤ n) (hk : n < k)
    (ha : binaryMiss m n) (hb : binaryMiss m k) : n < 8*m^2*(k-n) :=
  binary_pell_gap hm hn' hk (binary_first_root hm n).1.2.2 (binary_first_root hm k).1.2.2
    ((binary_miss_iff hm hev hn hn').mp ha)
    ((binary_miss_iff hm hev (hn.trans hk.le) (hn'.trans hk.le)).mp hb)

end TongWorld.ArithmeticCuts
