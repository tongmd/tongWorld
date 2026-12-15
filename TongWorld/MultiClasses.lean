import TongWorld.MultiUpper
import TongWorld.MultiScale
import TongWorld.ScaleGrid
import TongWorld.SupportedOrder

/-! # Residue classes at divisor rank -/

namespace TongWorld.ArithmeticCuts

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I]
    {R n m L r : ℕ}

/-- Start with a grid nq at modulus mL, so q is coprime to L.
A fixed multiplier congruent to one modulo m removes the entire
factor of n coprime to m at a constant cost in precision. -/
theorem multi_supported_witness (hR : 0 < R) (hn : Fintype.card I = R*n) (hm : 2 ≤ m) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MultiFeasible (fun i j : I => i+j) m R d ε ∧
        Nat.gcd d L = Nat.gcd (supportedOrder n m) L ∧
        (d:ℝ)*ε^(n-1) ≤ C := by
  have hpos : 0 < n := Nat.pos_of_mul_pos_left (hn ▸ Fintype.card_pos (α := I))
  obtain ⟨u,hu,hcop⟩ := supported_order_split hpos (by omega : 0 < m)
  have hp : 0 < u := Nat.pos_of_mul_pos_right (hu ▸ hpos)
  obtain ⟨c,hc,huc,hr⟩ := strip_multiplier hm hcop
  have hc' : (0:ℝ) < c := Nat.cast_pos.mpr hc
  obtain ⟨C,hC,h⟩ := multi_factored_upper I hR hn (hm.trans (Nat.le_mul_of_pos_right _ hL))
  refine ⟨C*(c:ℝ)^(n-1),by positivity,fun ε he hε => ?_⟩
  have hle : ε/(c:ℝ) ≤ 1 :=
    (div_le_one hc').mpr (hε.trans (show (1:ℝ) ≤ c by exact_mod_cast hc))
  obtain ⟨q,hf,hq,hb⟩ := h _ (div_pos he hc') hle
  have hqL := Nat.Coprime.of_dvd_right (dvd_mul_left L m) hq
  let d := supportedOrder n m*q
  have hd : n*q = u*d := by
    unfold d
    rw [← mul_assoc,← hu]
  have hf' := multi_reduce_modulus (dvd_mul_right m L) hf
  rw [hd] at hf'
  refine ⟨d,multi_strip hc huc hr hf',hqL.gcd_mul_right_cancel _,?_⟩
  have hmin : d ≤ n*q := hd.symm ▸ Nat.le_mul_of_pos_left d hp
  have hs := mul_le_mul_of_nonneg_right hb (pow_nonneg hc'.le (n-1))
  rw [mul_assoc,← mul_pow,div_mul_cancel₀ _ hc'.ne'] at hs
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin) (by positivity)).trans hs

/-- A fixed residue condition compatible with the supported part
of n can be imposed without increasing the exponent. -/
theorem multi_class_upper (hR : 0 < R) (hn : Fintype.card I = R*n)
    (hm : 2 ≤ m) (hL : 0 < L) (hr : Nat.gcd (supportedOrder n m) L ∣ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d, MultiFeasible (fun i j : I => i+j) m R d ε ∧ d ≡ r [MOD L] ∧
        (d:ℝ)*ε^(n-1) ≤ C := by
  obtain ⟨C,hC,h⟩ := multi_supported_witness I hR hn hm hL
  refine ⟨C*L,by positivity,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hg,hb⟩ := h ε he hu
  obtain ⟨u,ht,hr',hle⟩ := multi_class_lift hL hf (hg.symm ▸ hr)
  refine ⟨u,ht,hr',?_⟩
  have h' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hle)
    (pow_nonneg he.le (n-1))
  rw [Nat.cast_mul,mul_right_comm] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right hb (by positivity))

/-- An unconditional upper bound in every class. -/
theorem multi_class_full (hR : 0 < R) (hn : Fintype.card I = R*n)
    (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d, MultiFeasible (fun i j : I => i+j) m R d ε ∧ d ≡ r [MOD L] ∧ (d:ℝ)*ε^n ≤ C := by
  obtain ⟨C,hC,h⟩ := multi_unit_upper I hR hn (hm.trans (Nat.le_mul_of_pos_right _ hL))
  refine ⟨C*L,by positivity,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hg,hb⟩ := h ε he hu
  have hc := Nat.Coprime.of_dvd_right (dvd_mul_left L m) hg
  obtain ⟨u,ht,hr,hle⟩ := multi_class_lift hL (multi_reduce_modulus (dvd_mul_right m L) hf)
    (show Nat.gcd d L ∣ r by rw [hc.gcd_eq_one]; exact one_dvd _)
  refine ⟨u,ht,hr,?_⟩
  have h' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hle) (pow_nonneg he.le n)
  rw [Nat.cast_mul,mul_right_comm] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right hb (by positivity))

end TongWorld.ArithmeticCuts
