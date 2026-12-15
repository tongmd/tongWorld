import TongWorld.PrimeGap
import TongWorld.HalfBudget
import TongWorld.DoubleEnergy

/-! # Signed rounding from two cuts for a prime modulus -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- At a positive multiple of the modulus, the previous integer is a
signed representative. If it misses the energy budget, the multiple
cannot pay twice the integral lower bound. -/
private theorem multiple_below_double {m s N d : ℕ} {ε : ℝ}
    (hm : 5 ≤ m) (hd : 0 < d) (h0 : m ∣ d)
    (hlt : d < roundedBudget m s N ε false) :
    (d:ℝ)^2 * (ε^2*N) < 2*s := by
  have hd5 := hm.trans (Nat.le_of_dvd hd h0)
  have hprev : ((d-1:ℕ):ℝ)^2 * (ε^2*N) < s := by
    by_contra! hle
    apply (not_le_of_gt hlt)
    refine le_trans ?_ (Nat.sub_le d 1)
    apply Nat.sInf_le
    have hp : 0 < d-1 := by omega
    refine ⟨hp, (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]), Or.inr (Or.inl ?_)⟩
    rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
    exact_mod_cast h0
  have hd5' : (5:ℝ) ≤ d := by exact_mod_cast hd5
  have hsquare : (d:ℝ)^2 ≤ 2*((d-1:ℕ):ℝ)^2 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    nlinarith only [hd5', sq_nonneg ((d:ℝ)-5)]
  exact (mul_le_mul_of_nonneg_right hsquare (by positivity : 0 ≤ ε^2*N)).trans_lt
    (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hprev (by norm_num))

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {s R m : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j)) (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R)
    (hm : Nat.Prime m) (hm5 : 5 ≤ m) (hk : 2 ≤ Fintype.card J)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R)
    (he : 0 < ε)

include hc hi hn hs hr hm hm5 hk hp hz he

/-- Two independent cuts suffice above the half-modulus threshold.
Away from the zero and signed classes the two triangular bounds in
each cut charge four units of energy per missing dimension. -/
theorem prime_pair_rounding
    (hu : ((m:ℝ)-2)/2 < Real.sqrt ((s:ℝ)/Fintype.card I)/ε) (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict =
      roundedBudget m s (Fintype.card I) ε false := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 2) ≤ Fintype.card J by rwa [Fintype.card_fin])
  apply tensor_rounding_of_residues e _ (hc (f 0)) hn hs hr hm.two_le P hp
    (fun Z h => hz Z h _) he restrict
  rintro d hlt ⟨hd,B,G,Z,E,hP,ha,h,hE⟩ _
  rw [support_energy] at hE
  have hle := mul_le_mul_of_nonneg_left hE (sq_nonneg (d:ℝ))
  by_contra hb
  by_cases h0 : m ∣ d
  · have gap := two_cut_energy_gap e _ _ (hc (f 0)) (hi _ (f 1) (f.injective.ne (by decide)))
      hn hm.two_le hd hb B G Z E (hz Z hP _) (hz Z hP _) ha h
    exact (not_le_of_gt (multiple_below_double hm5 hd h0 hlt)) (gap.trans hle)
  have hbad (x : ℤ) (hx : x.natAbs < 2) : ¬ (m:ℤ) ∣ (d:ℤ)-x := by
    rcases (show x = 0 ∨ x = 1 ∨ x = -1 by omega) with rfl | rfl | rfl
    · rwa [sub_zero, Int.natCast_dvd_natCast]
    · exact fun hx => hb (Or.inl hx)
    · exact fun hx => hb (Or.inr (by simpa using hx))
  have hq : 2^2 ≤ 2*Fintype.card J := by omega
  have gap := prime_cut_gap e C hc hi hn hm hd hbad hq B G Z E (hz Z hP) ha h
  norm_num at gap
  exact (not_le_of_gt (below_half_budget hs (by omega) (by omega) hd he hu hlt).1)
    (gap.trans hle)

/-- The signed branch of the all-precision prime formula. -/
theorem prime_large (hu : (m:ℝ)-1 < Real.sqrt ((s:ℝ)/Fintype.card I)/ε) (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict =
      roundedBudget m s (Fintype.card I) ε false := by
  apply prime_pair_rounding e C hc hi hn hs hr hm hm5 hk P hp hz he
  linarith only [hu, Nat.cast_nonneg (α := ℝ) m]

end TongWorld.ArithmeticCuts
end
