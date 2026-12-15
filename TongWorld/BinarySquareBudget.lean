import TongWorld.BinarySquare
import TongWorld.BinarySpacing
import TongWorld.BinaryThreshold

/-! # Exact coprime rounding for two labels and even modulus -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {m d a : ℕ} {ε : ℝ}

/-- An admissible square root, including the cost of the opposite corner. -/
def squareBudget (m : ℕ) (ε : ℝ) (a : ℕ) : Prop :=
  0 < a ∧ binaryRoot m a ∧ 3*(a:ℝ)^2+(m:ℝ)^2 ≤ 4*((a:ℝ)^2)^2*ε^2

theorem squareBudget.feasible (h : squareBudget m ε a) (hm : 2 ≤ m) :
    CyclicFeasible 2 m (a^2) ε ∧ Nat.Coprime (a^2) m := by
  obtain ⟨ha,⟨t,ht,hr⟩,hu⟩ := h
  exact binary_coprime_signed_upper hm ha ht hr hu

/-- Every coprime grid below the energy cutoff is classified, including
nonminimal grids. Sufficiency holds without the cutoff. -/
theorem binary_coprime_iff (hm : 2 ≤ m) (hev : Even m) (hd : 1 < d)
    (hs : 400*(d:ℝ)*ε^2 < 301) :
    CyclicFeasible 2 m d ε ∧ Nat.Coprime d m ↔
      ∃ a : ℕ, d = a^2 ∧ squareBudget m ε a := by
  constructor
  · rintro ⟨hf,hc⟩
    obtain ⟨F,G,u,v,w,hE,h⟩ := binary_residual hf
    have hp : (0:ℝ) < d := Nat.cast_pos.mpr hf.1
    have hsmall : 100*(∑ s, F s^2) < 301*(d:ℤ) := by
      exact_mod_cast (show 100*((∑ s, F s^2:ℤ):ℝ) < 301*(d:ℝ) by
        linarith only [hE,mul_lt_mul_of_pos_right hs hp])
    obtain ⟨t,ht,hr,hL⟩ := binary_square_energy hev hd hc F G u v w h hsmall
    have ha : d = t.natAbs^2 := by
      simpa [Int.natAbs_pow] using (congrArg Int.natAbs ht).symm
    have hpos : 0 < t.natAbs := Nat.pos_of_ne_zero (by intro h0; rw [h0] at ha; norm_num at ha; omega)
    refine ⟨t.natAbs,ha,hpos,⟨t,ht.trans (by exact_mod_cast ha),hr⟩,?_⟩
    have hl : 3*(d:ℝ)+(m:ℝ)^2 ≤ ((∑ s, F s^2:ℤ):ℝ) := by exact_mod_cast hL
    simpa only [ha,Nat.cast_pow] using hl.trans hE
  · rintro ⟨a,rfl,ha⟩
    exact ha.feasible hm

/-- The coprime minimum is the square of the first positive representative
of ±1 modulo m meeting the scalar energy inequality. -/
theorem binary_coprime_rounding (hm : 2 ≤ m) (hev : Even m) (he : 0 < ε)
    (hu : ε*(m:ℝ) ≤ 1/2000) :
    ∃ a : ℕ, cyclicMinimum 2 m ε true = a^2 ∧ IsLeast {b | squareBudget m ε b} a := by
  obtain ⟨he',hs⟩ := binary_threshold_small (by exact_mod_cast hm) he hu
  obtain ⟨hf,hc⟩ := (cyclic_radix_minimum (by decide : 0 < 2) hm he true).1
  have hd := binary_denominator_six hm he he' hf
  have hb := binary_coprime_window hm he
  obtain ⟨a,ha,hw⟩ := (binary_coprime_iff hm hev
    (show 1 < cyclicMinimum 2 m ε true by omega) (ε := ε)
    (by linarith only [hs,hb])).mp ⟨hf,hc rfl⟩
  refine ⟨a,ha,hw,?_⟩
  intro b hb
  obtain ⟨hf',hc'⟩ := squareBudget.feasible hb hm
  have hle := cyclic_minimum_le (coprime := true) hf' (fun _ => hc')
  rw [ha] at hle
  exact le_of_not_gt (fun hgt => (not_lt_of_ge hle) (Nat.pow_lt_pow_left hgt (by decide)))

/-- A consequence for the actual minimum, including any ties in the rank-one data. -/
theorem binary_even_residue (hm : 2 ≤ m) (hev : Even m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, IsSquare (cyclicMinimum 2 m ε true) ∧
      cyclicMinimum 2 m ε true ≡ 1 [MOD m] := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  filter_upwards [Ioc_mem_nhdsGT (by positivity : (0:ℝ) < (1/2000)/(m:ℝ))] with ε hε
  obtain ⟨a,ha,⟨_,⟨t,ht,hr⟩,_⟩,_⟩ :=
    binary_coprime_rounding hm hev hε.1 ((le_div_iff₀ hp).mp hε.2)
  rw [ha]
  refine ⟨⟨a,sq _⟩,Int.natCast_modEq_iff.mp ?_⟩
  simpa only [ht,Int.natCast_pow,Int.natCast_one,one_pow] using hr.pow 2

end TongWorld.ArithmeticCuts
