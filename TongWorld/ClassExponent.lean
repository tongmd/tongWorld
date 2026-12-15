import TongWorld.RecordClass
import TongWorld.CyclicValuation
import TongWorld.FixedCyclicBounds

/-! # Minimum denominator growth under an arbitrary residue constraint -/

namespace TongWorld.ArithmeticCuts
open Filter Topology
variable {I H : Type*} [Fintype I] [DecidableEq I] [Group H] [MulAction H I]
    {m L r : ℕ} {ε : ℝ} {D : I → I → I} (o : I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)

include ht hD

/-- All residue classes are attainable, including when the order-optimal
exponent for this class is not known. -/
theorem class_minimum_spec (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) (he : 0 < ε) :
    MergeFeasible D m (classMinimum D m L r ε) ε ∧
      classMinimum D m L r ε ≡ r [MOD L] := by
  obtain ⟨_,_,h⟩ := record_class_full o ht hD hm hL
  have hε : 0 < min ε 1 := lt_min he one_pos
  obtain ⟨d,hf,hc,_⟩ := h _ hε (min_le_right _ _)
  obtain ⟨u,⟨hd,a,b,c,A,G,E,ha,hg,hE⟩,hr,_⟩ :=
    grid_class_lift hL hf (show Nat.gcd d L ∣ r by rw [hc.gcd_eq_one]; exact one_dvd _)
  let S := {d | MergeFeasible D m d ε ∧ d ≡ r [MOD L]}
  refine Nat.sInf_mem (s := S) ⟨u,⟨hd,a,b,c,A,G,E,ha,hg,hE.trans ?_⟩,hr⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le (min_le_left _ _) 2) (by positivity)

/-- If the least common part with L can be realized at exponent N−1,
divisibility of r by gcd(N,m,L) is the full criterion. -/
theorem class_denominator_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : 0 < L) (hw : ClassWitness D m L) (r : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum D m L r ε:ℝ)*ε^classExponent (Fintype.card I) m L r ∧
      (classMinimum D m L r ε:ℝ)*ε^classExponent (Fintype.card I) m L r ≤ b := by
  obtain ⟨C,hC,h⟩ := record_class_upper o ht hD hm hL hw r
  let K := (Real.sqrt (Fintype.card I))^Fintype.card I
  have hi : 0 < Fintype.card I := by omega
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min (1/2) (1/K),C,lt_min (by norm_num) (by positivity),hC,fun ε he hu => ?_⟩
  obtain ⟨hf,hr⟩ := class_minimum_spec o ht hD hm hL r he
  obtain ⟨e,hf',hr',hb⟩ := h ε he (by linarith)
  have hle : classMinimum D m L r ε ≤ e :=
    Nat.sInf_le (s := {d | MergeFeasible D m d ε ∧ d ≡ r [MOD L]}) ⟨hf',hr'⟩
  refine ⟨?_,le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)) hb⟩
  unfold classExponent
  split
  · exact (min_le_left _ _).trans (record_lower o D ht hD hn hm he hu hf)
  next hbad =>
    have hl := record_missing_gcd o D ht hD he hf (fun hd =>
      hbad ((hr.dvd_iff (Nat.gcd_dvd_right _ _)).mp ((Nat.gcd_dvd_left _ _).trans hd)))
    refine (min_le_right _ _).trans ((div_le_iff₀ hK).mpr ?_)
    rw [mul_pow,mul_comm ((Real.sqrt (Fintype.card I))^_),← mul_assoc] at hl
    exact hl

/-- Every finite exact endpoint merge admits the classification for L dividing m. -/
theorem record_class_bounds (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : L ∣ m) (r : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum D m L r ε:ℝ)*ε^classExponent (Fintype.card I) m L r ∧
      (classMinimum D m L r ε:ℝ)*ε^classExponent (Fintype.card I) m L r ≤ b :=
  class_denominator_bounds o ht hD hn hm (Nat.pos_of_dvd_of_pos hL (by omega))
    (record_class_witness o ht hD hm hL) r

theorem record_class_limit (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m)
    (hL : L ∣ m) (r : ℕ) :
    Tendsto (fun ε : ℝ => Real.log (classMinimum D m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (classExponent (Fintype.card I) m L r:ℝ)) := by
  obtain ⟨_,_,ha,hb,h⟩ := record_class_bounds o ht hD hn hm hL r
  exact denominator_exponent (D := classMinimum D m L r) ha hb h

omit ht hD
variable {N : ℕ}

/-- For cyclic addition there is no divisibility assumption on L. -/
theorem cyclic_class_bounds (hN : 2 ≤ N) (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/3 →
      a ≤ (classMinimum (@cyclicDecoder N) m L r ε:ℝ)*ε^classExponent N m L r ∧
      (classMinimum (@cyclicDecoder N) m L r ε:ℝ)*ε^classExponent N m L r ≤ b := by
  letI : NeZero N := ⟨by omega⟩
  have hw : ClassWitness (@cyclicDecoder N) m L := by
    unfold ClassWitness
    simp only [Fintype.card_fin,← cyclic_feasible_iff_merge]
    exact cyclic_class_witness hN hm hL
  simpa only [Fintype.card_fin] using class_denominator_bounds (0:Fin N) (cyclicDecoder_reach N)
    (cyclicDecoder_exact N) (by simpa using hN) hm hL hw r

theorem cyclic_class_limit (hN : 2 ≤ N) (hm : 2 ≤ m) (hL : 0 < L) (r : ℕ) :
    Tendsto (fun ε : ℝ => Real.log (classMinimum (@cyclicDecoder N) m L r ε:ℝ) / Real.log ε⁻¹)
      (𝓝[>] 0) (𝓝 (classExponent N m L r:ℝ)) := by
  obtain ⟨_,_,ha,hb,h⟩ := cyclic_class_bounds hN hm hL r
  exact denominator_exponent (D := classMinimum (@cyclicDecoder N) m L r) ha hb h

end TongWorld.ArithmeticCuts
