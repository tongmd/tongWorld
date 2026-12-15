import TongWorld.SlotPacking
import TongWorld.PrimeGap
import TongWorld.ThreeLevels

/-! # Sharp prime-modulus energies from quadratic three-label blocks -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {s R p d : ℕ} {ε : ℝ}

/-- For a coprime denominator passing the quadratic test, the specified
singleton cuts attain the better of the diagonal and two-entry costs. -/
theorem slot_prime_quadratic_iff (J : Type*) [Fintype J] [Nonempty J] (hs : 0 < s)
    (hn : 3 * Fintype.card J * s = s + R) (hp : Nat.Prime p) (hd : 0 < d)
    (hc : Nat.Coprime p d) (hq : quadraticResidueTest p d) :
    TensorFeasible (slotTensor J s) (slotConstraints J s R) p d ε ↔
      (s:ℝ) * min ((residueDistance d p:ℝ)^2) (2 * Fintype.card J) ≤
        (d:ℝ)^2 * (ε^2 * (3 * Fintype.card J * s)) := by
  let e := manyDiagonalWords (SlotLabels J s) J
  have hcard : Fintype.card (SlotLabels J s) = 3 * Fintype.card J * s := by
    simp only [SlotLabels,Fintype.card_prod,Fintype.card_fin]
    ring
  have hcast : (Fintype.card (SlotLabels J s):ℝ) = 3 * Fintype.card J * s := by
    exact_mod_cast hcard
  have hK : 0 < Fintype.card J := Fintype.card_pos
  rcases le_total ((residueDistance d p:ℝ)^2) (2 * Fintype.card J) with hlo|hhi
  · have hr : s ≤ R := by
      have := Nat.mul_le_mul_right s (show 2 ≤ 3 * Fintype.card J by omega)
      omega
    rw [min_eq_left hlo,← hcast]
    exact prime_fixed_iff e slotCut (many_diagonal_separates _) (many_diagonal_independent _)
      (hcard.trans hn) hr hp hd hc (by exact_mod_cast hlo) (slotConstraints J s R)
      (fun _ h j => rank_bound_inst (cp_every_cut h (slotCut j)))
      (fun _ h j => rank_bound_inst (h j))
  constructor
  · rintro ⟨_,B,G,Z,E,hz,ha,h,hE⟩
    have hbad (x : ℤ) (hx : x.natAbs < residueDistance d p) : ¬ (p:ℤ) ∣ (d:ℤ)-x := by
      intro hdiv
      apply residue_distance_lower d hp.pos x hx
      exact Int.natCast_dvd_natCast.mp (by simpa using hdiv)
    have hlow := prime_cut_gap_min e slotCut (many_diagonal_separates _)
      (many_diagonal_independent _) (hcard.trans hn) hp hd hbad B G Z E
      (fun j => rank_bound_inst (hz j)) ha h
    rw [slotTensor,support_energy,hcast] at hE
    exact hlow.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
  intro herr
  rw [min_eq_right hhi] at herr
  apply pack_slots_feasible J s hn
  refine three_quadratic hd ?_ hq
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)*Fintype.card J)
  linarith only [herr]

/-- A square root of minus one in the lower half of the residue interval
gives the exact threshold s min(d², 2K) for K specified singleton cuts. -/
theorem slot_prime_iff (J : Type*) [Fintype J] [Nonempty J] (hs : 0 < s)
    (hn : 3 * Fintype.card J * s = s + R) (hp : Nat.Prime p) (hd : 0 < d)
    (hhalf : 2*d ≤ p) (hroot : p ∣ d^2+1) :
    TensorFeasible (slotTensor J s) (slotConstraints J s R) p d ε ↔
      (s:ℝ) * min ((d:ℝ)^2) (2 * Fintype.card J) ≤
        (d:ℝ)^2 * (ε^2 * (3 * Fintype.card J * s)) := by
  have hlt : d < p := by omega
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlt)
  have hq : quadraticResidueTest p d :=
    Or.inr (Or.inr (Or.inr (Or.inr (by exact_mod_cast hroot))))
  have hdist : residueDistance d p = d := by
    rw [residueDistance,Nat.mod_eq_of_lt hlt,min_eq_left (by omega)]
  rw [slot_prime_quadratic_iff J hs hn hp hd hc hq, hdist]

end TongWorld.ArithmeticCuts
