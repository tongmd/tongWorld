import TongWorld.PowerBudget
import TongWorld.PowerFixed
import TongWorld.PowerDivisor
import TongWorld.PrimeProfile

/-! # Exact rounding at all precisions for prime powers -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {s R m : ℕ} {ε : ℝ}

/-- In the intermediate interval a nonunit candidate is advanced by one. -/
def powerProfile (m s N : ℕ) (ε : ℝ) : ℕ :=
  let u := Real.sqrt ((s:ℝ)/N)/ε
  if u ≤ 1 then 1 else if u ≤ (m:ℝ)-1 then powerBudget m s N ε
  else roundedBudget m s N ε false

theorem power_profile (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j)) (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R)
    (hm : IsPrimePow m) (hm5 : 5 ≤ m) (hk : ((m+1)/2)^2 ≤ Fintype.card J)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R)
    (he : 0 < ε) (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict = powerProfile m s (Fintype.card I) ε := by
  have hn' : 0 < Fintype.card I := by omega
  have hk' : Fintype.card (Fin 3) ≤ Fintype.card J := by
    rw [Fintype.card_fin]
    exact le_trans (by decide : 3 ≤ 2^2) ((Nat.pow_le_pow_left (by omega : 2 ≤ (m+1)/2) 2).trans hk)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hk'
  unfold powerProfile
  dsimp only
  split
  · exact unit_minimum e _ (hc (f 0)) hn hs hr hm.one_lt P hp (fun Z h => hz Z h _) he
      (by assumption) restrict
  next h1 =>
    split
    next hu =>
      have hscale := And.intro (lt_of_not_ge h1) hu
      obtain ⟨hd,_,hcop,herr⟩ := power_budget_upper hs hn' hm hm5 he hscale
      apply tensor_offset_minimum e hn hs hr P hp hm.one_lt hd hcop herr _ restrict
      rintro d hlt ⟨hd',B,G,Z,E,hP,ha,h,hE⟩
      rw [support_energy] at hE
      have he' := mul_le_mul_of_nonneg_left hE (sq_nonneg (d:ℝ))
      obtain ⟨hlt',hcases⟩ := power_budget_alternatives hs hn' hm hm5 he hscale hd' hlt
      rcases hcases with hlt'' | ⟨_,hc',hsmall⟩
      · obtain ⟨q,hq,hbad,hsmall⟩ := many_budget_lower_general hs hn' hm.pos hm5 he hscale hd' hlt''
        have hq' := hq.trans ((Nat.pow_le_pow_left (by omega : m/2 ≤ (m+1)/2) 2).trans hk)
        have hb (x : ℤ) (hx : x.natAbs < q) : ¬ m ∣ ((d:ℤ)-x).natAbs :=
          fun hdiv => hbad x hx (by simpa using Int.natCast_dvd_natCast.mpr hdiv)
        have gap := power_cut_gap e C hc hi hn hm.one_lt hd' hm (dvd_mul_right _ _) hb hq'
          B G Z E (hz Z hP) ha h
        exact (not_le_of_gt hsmall) (gap.trans he')
      obtain ⟨b,hb,hdiv,hbad⟩ := power_divisor hm hd' hlt' hc'
      have hq : (min d ((m+1)/2))^2 ≤ Fintype.card J :=
        (Nat.pow_le_pow_left (min_le_right _ _) _).trans hk
      have gap := power_cut_gap e C hc hi hn hm.one_lt hd' hb hdiv
        (fun x hx => hbad x (lt_of_lt_of_le hx (min_le_left _ _))) hq
        B G Z E (hz Z hP) ha h
      rcases le_total d ((m+1)/2) with hle | hle
      · rw [min_eq_left hle] at gap
        have hsd := (gap.trans he')
        have hse := le_of_mul_le_mul_left hsd (by positivity : 0 < (d:ℝ)^2)
        have hroot : ε < Real.sqrt ((s:ℝ)/Fintype.card I) := (one_lt_div he).mp hscale.1
        have hs' := pow_lt_pow_left₀ hroot he.le (by decide : 2 ≠ 0)
        rw [Real.sq_sqrt (by positivity)] at hs'
        exact (not_le_of_gt ((lt_div_iff₀ (by positivity)).mp hs')) hse
      · rw [min_eq_right hle] at gap
        exact (not_le_of_gt hsmall) (gap.trans he')
    next hu =>
      apply triple_rounding e _ _ _ (hc (f 0)) (hi _ (f 1) (f.injective.ne (by decide)))
        (hi _ (f 2) (f.injective.ne (by decide))) (hi _ _ (f.injective.ne (by decide)))
        hn hs hr P hp (fun Z h => hz Z h _) (fun Z h => hz Z h _) (fun Z h => hz Z h _)
        (by omega) hm he
      linarith only [lt_of_not_ge hu, Nat.cast_nonneg (α := ℝ) m]

/-- With one reserved coordinate there is a distinct independent
block for every nonempty subset of the remaining coordinates. -/
theorem diagonal_power_profile (J : Type*) [Fintype J]
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R)
    (hm : IsPrimePow m) (hm5 : 5 ≤ m) (hk : ((m+1)/2)^2 ≤ 2^Fintype.card J-1)
    (he : 0 < ε) (restrict : Bool) :
    let T := supportTensor (manyDiagonalWords I J)
    let a := powerProfile m s (Fintype.card I) ε
    tensorMinimum T (CPBound R) m ε restrict = a ∧ tensorMinimum T (EveryCut R) m ε restrict = a := by
  have hcard : ((m+1)/2)^2 ≤ Fintype.card (ManyParts J) := by rwa [many_parts_card]
  have h := power_profile (ε := ε) (manyDiagonalWords I J) manyPartCut (many_part_separates I)
    (many_part_independent I) hn hs hr hm hm5 hcard
  exact ⟨h _ (fun _ hp => hp) (fun _ hp _ => cp_every_cut hp _) he restrict,
    h _ (fun _ hp => cp_every_cut hp) (fun _ hp _ => hp _) he restrict⟩

end TongWorld.ArithmeticCuts
end
