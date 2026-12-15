import TongWorld.TorsionExponent
import TongWorld.FiniteProfile
import TongWorld.EquivMinimum

/-! # Reading the isomorphism type from finite tests at one tolerance -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- A single bit of denominator data, defined without any group structure. -/
def lowGrid (D : I → I → I) (m L r : ℕ) (ε : ℝ) : Prop :=
  ∃ d : ℕ, MergeFeasible D m d ε ∧ d ≡ r [MOD L] ∧
    2*(d:ℝ)*((Fintype.card I:ℝ)^2*ε)^Fintype.card I < 1

/-- Test only divisors of the specified order, with the residue strictly smaller. -/
def sameGridTests (D : I → I → I) (E : K → K → K) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ∣ N → ∀ r : ℕ, r ∣ N → r < N →
    (lowGrid D m N r ε ↔ lowGrid E m N r ε)

variable (I) [AddCommGroup I] {m L : ℕ}

/-- In the small-tolerance limit the bit reads exactly the gcd condition. -/
theorem low_grid_eventually (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      lowGrid (fun i j : I => i+j) m L r ε ↔ Nat.gcd (torsionSize I m) L ∣ r := by
  by_cases hd : Nat.gcd (torsionSize I m) L ∣ r
  · obtain ⟨_,C,_,_,h⟩ := torsion_class_bounds I hn hm hL r
    rw [show torsionExponent I m L r = Fintype.card I - 1 from if_pos hd] at h
    let B := 2*((Fintype.card I:ℝ)^2)^Fintype.card I
    have hlim : Tendsto (fun ε : ℝ => C*ε*B) (𝓝[>] 0) (𝓝 0) := by
      have he : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (he.const_mul C).mul_const B
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3),
      hlim.eventually (gt_mem_nhds zero_lt_one)] with ε he hε
    obtain ⟨hf,hr⟩ := class_minimum_spec 0 (addition_reach I) (addition_exact I) hm hL r he.1
    refine ⟨fun _ => hd,fun _ => ⟨_,hf,hr,?_⟩⟩
    have hu := mul_le_mul_of_nonneg_right (h ε he.1 he.2).2 he.1.le
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card I)] at hu
    have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (show 0 ≤ B by
      unfold B; positivity)) hε
    rw [mul_pow]
    unfold B at hh
    convert hh using 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with ε he
    refine ⟨?_,fun h => (hd h).elim⟩
    rintro ⟨d,hf,hr,hs⟩
    exact (hr.dvd_iff (Nat.gcd_dvd_right _ _)).mp
      ((Nat.gcd_dvd_left _ _).trans (torsion_grid_dvd hm he hf hs))

variable (K) [AddCommGroup K]

/-- Isomorphic tables have identical answers at every tolerance. -/
theorem equiv_grid_tests (e : I ≃+ K) (N : ℕ) (ε : ℝ) :
    sameGridTests (fun i j : I => i+j) (fun i j : K => i+j) N ε := by
  intro m _ _ r _ _
  simp only [lowGrid,equiv_merge_feasible e,Fintype.card_congr e.toEquiv]

/-- One common sufficiently small tolerance suffices to distinguish a pair.
No limits of measured logarithms are required. -/
theorem grid_reconstruction (hn : 2 ≤ Fintype.card I) (h : Fintype.card I = Fintype.card K) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      sameGridTests (fun i j : I => i+j) (fun i j : K => i+j) (Fintype.card I) ε ↔
        Nonempty (I ≃+ K) := by
  by_cases he : Nonempty (I ≃+ K)
  · exact Eventually.of_forall fun ε => ⟨fun _ => he,fun _ =>
      equiv_grid_tests I K he.some _ ε⟩
  have hd := mt (finite_proper_profile_iff I K h).mp he
  push_neg at hd
  obtain ⟨m,hm,hmd,r,hr,hrn,hdiff⟩ := hd
  have hL : 0 < Fintype.card I := by omega
  filter_upwards [low_grid_eventually I hn hm hL r,low_grid_eventually K
    (by omega) hm hL r] with ε hI hK
  refine ⟨fun ht => ?_,fun hi => (he hi).elim⟩
  have hg := hI.symm.trans ((ht m hm hmd r hr hrn).trans hK)
  exact (hdiff (by simp only [torsionExponent,hg,← h])).elim

end TongWorld.ArithmeticCuts
