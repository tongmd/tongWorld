import TongWorld.SlotPacking
import TongWorld.MatrixZeroUpper
import TongWorld.PowerDivisor
import TongWorld.PowerGap
import TongWorld.PowerResidue
import TongWorld.CapacityTest

/-! # The sharp number of singleton cuts at denominator m for a prime power m -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {m s R : ℕ} {ε : ℝ}

private theorem square_power (hm : IsPrimePow m) : IsPrimePow (m*m) := by
  rw [← sq]
  exact hm.pow (by decide : 2 ≠ 0)

private theorem double_le_square (hm : IsPrimePow m) : 2*m ≤ m*m :=
  Nat.mul_le_mul_right _ hm.one_lt

/-- At d = m, the prime power m² forces at least s invisible labels.
For each such label the nearest allowed numerator is at distance m. -/
theorem power_self_capacity_lower {I : Type*} [Fintype I] (hn : Fintype.card I = s+R)
    (hm : IsPrimePow m) (hf : CapacityTest I R m m ε) :
    (s:ℝ)*(m:ℝ)^2 ≤ (m:ℝ)^2*(ε^2*Fintype.card I) := by
  obtain ⟨c,_,hcap,hE⟩ := hf
  let T := Finset.univ.filter (fun i => ¬ m*m ∣ c i)
  have ht : T.card ≤ R := hcap (m*m) (square_power hm) dvd_rfl
  have hs : s ≤ Tᶜ.card := by rw [Finset.card_compl,hn]; omega
  calc
    (s:ℝ)*(m:ℝ)^2 ≤ (Tᶜ.card:ℝ)*(m:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (sq_nonneg _)
    _ = ∑ _i ∈ Tᶜ, (m:ℝ)^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ Tᶜ, ((m:ℝ)-c i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hc : m*m ∣ c i := by simpa [T] using hi
      rcases Nat.eq_zero_or_pos (c i) with h | h
      · simp [h]
      have hlarge : 2*(m:ℝ) ≤ c i := by
        exact_mod_cast (double_le_square hm).trans (Nat.le_of_dvd h hc)
      rw [← sq_abs ((m:ℝ)-c i)]
      apply pow_le_pow_left₀ (by positivity)
      exact le_trans (by linarith only [hlarge]) (neg_le_abs _)
    _ ≤ ∑ i, ((m:ℝ)-c i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hE

private theorem slot_size (J : Type*) [Fintype J] (s : ℕ) :
    Fintype.card (SlotLabels J s) = 3 * Fintype.card J * s := by
  simp only [SlotLabels,Fintype.card_prod,Fintype.card_fin]
  ring

private theorem slot_size_cast (J : Type*) [Fintype J] (s : ℕ) :
    (Fintype.card (SlotLabels J s):ℝ) = 3 * Fintype.card J * s := by
  rw [slot_size]
  push_cast
  rfl

/-- On the specified singleton cuts, the least scaled energy is exactly
s times the smaller of m² and the number of cuts. -/
theorem slot_power_iff (J : Type*) [Fintype J] [Nonempty J] (hs : 0 < s)
    (hn : 3 * Fintype.card J * s = s + R) (hm : IsPrimePow m) :
    TensorFeasible (slotTensor J s) (slotConstraints J s R) m m ε ↔
      (s:ℝ) * min ((m:ℝ)^2) (Fintype.card J:ℝ) ≤
        (m:ℝ)^2 * (ε^2 * (3 * Fintype.card J * s)) := by
  let e := manyDiagonalWords (SlotLabels J s) J
  have hcard := (slot_size J s).trans hn
  have hK : 0 < Fintype.card J := Fintype.card_pos
  have hmp := hm.pos
  constructor
  · rintro ⟨hd,B,G,Z,E,hz,ha,h,hE⟩
    have hq : m ≤ min m (m*m-m) := by have := double_le_square hm; omega
    have hlow := power_cut_gap_min e slotCut (many_diagonal_separates _)
      (many_diagonal_independent _) hcard hm.one_lt hd (square_power hm) dvd_rfl
      (neighbor_distance hq) B G Z E (fun j => rank_bound_inst (hz j)) ha h
    rw [slotTensor,support_energy,slot_size_cast] at hE
    exact hlow.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
  intro herr
  rcases le_total ((m:ℝ)^2) (Fintype.card J:ℝ) with hlo|hhi
  · rw [min_eq_left hlo,← slot_size_cast] at herr
    have hr : s ≤ R := by
      have hle := Nat.mul_le_mul_right s (show 2 ≤ 3 * Fintype.card J by omega)
      omega
    have hdist : residueDistance m (m*m) ≤ m := (min_le_left _ _).trans (Nat.mod_le _ _)
    have hd : (residueDistance m (m*m):ℝ)^2 * s ≤ (s:ℝ) * (m:ℝ)^2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hdist) 2) (by positivity)
    obtain ⟨hd',B,G,Z,E,hz,ha,h,hE⟩ := distance_upper e hcard hr hm.one_lt hmp
      (Nat.mul_pos hmp hmp) (fun _ _ h => Or.inl h) (hd.trans herr)
    exact ⟨hd',B,G,Z,E,fun j => rank_bound_inst (cp_every_cut hz (slotCut j)),ha,h,hE⟩
  rw [min_eq_right hhi] at herr
  apply pack_slots_feasible J s hn
  apply identity_zero_upper (s := 1) (R := 2) (by decide) hmp dvd_rfl
  rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
  push_cast
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)*Fintype.card J)
  linarith only [herr]

/-- With fewer than m² specified cuts there is a positive tolerance where
the packed tensor is feasible but no common bounded diagonal list passes. -/
theorem slot_power_sharp (J : Type*) [Fintype J] [Nonempty J] (hs : 0 < s)
    (hn : 3 * Fintype.card J * s = s + R) (hm : IsPrimePow m) (hk : Fintype.card J < m^2) :
    let ε := Real.sqrt (1/3) / m
    0 < ε ∧ TensorFeasible (slotTensor J s) (slotConstraints J s R) m m ε ∧
      ¬ CapacityTest (SlotLabels J s) R m m ε := by
  dsimp only
  have hmp := hm.pos
  have hlt : (Fintype.card J:ℝ) < (m:ℝ)^2 := by exact_mod_cast hk
  have he : (m:ℝ)^2 * ((Real.sqrt (1/3) / m)^2 * (3 * Fintype.card J * s)) =
      (s:ℝ)*Fintype.card J := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
    field_simp
    ring
  refine ⟨by positivity,(slot_power_iff J hs hn hm).mpr ?_,?_⟩
  · rw [he,min_eq_right hlt.le]
  intro hf
  have hlow := power_self_capacity_lower ((slot_size J s).trans hn) hm hf
  rw [slot_size_cast, he] at hlow
  exact (not_lt_of_ge hlow) (mul_lt_mul_of_pos_left hlt (by positivity))

end TongWorld.ArithmeticCuts
