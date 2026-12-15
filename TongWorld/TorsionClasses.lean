import TongWorld.TorsionObstruction
import TongWorld.OrderClasses

/-! # Residue classes and the torsion divisor of the unrestricted minimum -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable (I : Type*) [Fintype I] [DecidableEq I] [AddCommGroup I] {m L : ℕ}

/-- A class can contain a multiple of the torsion size precisely when
its residue is divisible by the common divisor of that size and the period. -/
def torsionExponent (m L r : ℕ) : ℕ :=
  if Nat.gcd (torsionSize I m) L ∣ r then Fintype.card I - 1 else Fintype.card I

/-- One family with the prescribed gcd suffices for all compatible residues.
In an incompatible class, every feasible denominator misses the torsion
divisor and the general upper bound attains the resulting larger exponent. -/
theorem torsion_class_of_witness (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) (hL : 0 < L)
    (hw : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible (fun i j : I => i+j) m d ε ∧
        Nat.gcd d L = Nat.gcd (torsionSize I m) L ∧ (d:ℝ)*ε^(Fintype.card I-1) ≤ C)
    (r : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^torsionExponent I m L r ∧
      (classMinimum (fun i j : I => i+j) m L r ε:ℝ)*ε^torsionExponent I m L r ≤ b := by
  unfold torsionExponent
  split
  next hr =>
    obtain ⟨C,hC,h⟩ := hw
    refine ⟨1/2,C*L,by norm_num,by positivity,fun ε he hu => ?_⟩
    obtain ⟨d,hf,hg,hb⟩ := h ε he (by linarith)
    have hmin := (class_minimum_spec 0 (addition_reach I) (addition_exact I) hm hL r he).1
    exact ⟨record_lower 0 _ (addition_reach I) (addition_exact I) hn hm he hu hmin,
      class_lift_bound hL he hf (hg.symm ▸ hr) hb⟩
  next hr =>
    have hn' : 0 < Fintype.card I := Fintype.card_pos
    obtain ⟨C,hC,h⟩ := record_class_full 0 (addition_reach I) (addition_exact I) hm hL
    refine ⟨1/(2*((Fintype.card I:ℝ)^2)^Fintype.card I),C*L,
      by positivity,by positivity,fun ε he hu => ?_⟩
    obtain ⟨d,hf,hcop,hb⟩ := h ε he (by linarith)
    obtain ⟨hmin,hres⟩ := class_minimum_spec 0 (addition_reach I) (addition_exact I) hm hL r he
    exact ⟨torsion_grid_lower hm he hmin (fun hd =>
      hr ((hres.dvd_iff (Nat.gcd_dvd_right _ _)).mp ((Nat.gcd_dvd_left _ _).trans hd))),
      class_lift_bound hL he hf (by rw [hcop.gcd_eq_one]; exact one_dvd _) hb⟩

/-- At the unrestricted scale, multiplying the normalized upper bound by
one further power of the tolerance excludes every grid missing the divisor. -/
theorem torsion_minimum_divisibility (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, torsionSize I m ∣ mergeMinimum (fun i j : I => i+j) m ε false := by
  obtain ⟨_,C,_,_,hb⟩ := addition_denominator_bounds I hn hm false
  have hn' : 0 < Fintype.card I := Fintype.card_pos
  have ha : 0 < 1/(2*((Fintype.card I:ℝ)^2)^Fintype.card I) := by positivity
  have hlim : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    have hε : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hε.const_mul C
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3),
    hlim.eventually (gt_mem_nhds ha)] with ε he hε
  have hu := (hb ε he.1 he.2).2
  rw [show recordExponent (Fintype.card I) m false = Fintype.card I - 1 by
    simp [recordExponent]] at hu
  have hx := mul_le_mul_of_nonneg_right hu he.1.le
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hn'] at hx
  have hf := (merge_minimum_spec 0 _ (addition_reach I) (addition_exact I) hm he.1 false).1
  by_contra hd
  exact (not_le.mpr hε) ((torsion_grid_lower hm he.1 hf hd).trans hx)

end TongWorld.ArithmeticCuts
