import TongWorld.ManyBudget
import TongWorld.ManyGap
import TongWorld.PrimeLarge
import TongWorld.ManyDiagonal
import TongWorld.TripleRounding

/-! # An exact denominator formula at every precision for prime moduli -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I J : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]
    [Fintype I] [Fintype J] {s R m : ℕ} {ε : ℝ}

/-- The three regimes are the constant value one, rounding the
negative representative, and rounding to a signed unit. -/
def primeProfile (m s N : ℕ) (ε : ℝ) : ℕ :=
  let u := Real.sqrt ((s:ℝ)/N)/ε
  if u ≤ 1 then 1 else if u ≤ (m:ℝ)-1 then manyBudget m s N ε
  else roundedBudget m s N ε false

theorem unit_minimum (e : I ↪ Entries A) (C : V → Prop) (hc : Separates e C)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (he : 0 < ε) (hu : Real.sqrt ((s:ℝ)/Fintype.card I)/ε ≤ 1) (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict = 1 := by
  have hn' : 0 < Fintype.card I := by omega
  have ha : Real.sqrt ((s:ℝ)/Fintype.card I) ≤ ε := (div_le_one he).mp hu
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
  rw [Real.sq_sqrt (by positivity)] at hb
  have hle : roundedBudget m s (Fintype.card I) ε false ≤ 1 := by
    apply Nat.sInf_le
    refine ⟨by decide,?_,Or.inl (by simp)⟩
    simpa only [Nat.cast_one,one_pow,div_one] using (div_le_iff₀ (by positivity)).mp hb
  have heq := le_antisymm hle (roundedBudget_spec hm hs hn' he false).1
  refine Eq.trans ?_ heq
  apply tensor_rounding_of_residues e C hc hn hs hr hm P hp hz he restrict
  intro d hd hf _
  exact ((not_lt_of_ge hf.1) (hd.trans_le hle)).elim

theorem prime_profile_half (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j)) (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R)
    (hm : Nat.Prime m) (hm5 : 5 ≤ m) (hk : (m/2)^2 ≤ 2*Fintype.card J)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R)
    (he : 0 < ε) (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict = primeProfile m s (Fintype.card I) ε := by
  have hn' : 0 < Fintype.card I := by omega
  have htwo : 2 ≤ Fintype.card J := by
    have hpow := Nat.pow_le_pow_left (by omega : 2 ≤ m/2) 2
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 2) ≤ Fintype.card J by rwa [Fintype.card_fin])
  unfold primeProfile
  dsimp only
  split
  · exact unit_minimum e _ (hc (f 0)) hn hs hr hm.two_le P hp (fun Z h => hz Z h _) he
      (by assumption) restrict
  next h1 =>
    split
    next hu =>
      have hscale := And.intro (lt_of_not_ge h1) hu
      obtain ⟨hd,hcop,herr⟩ := many_budget_upper hs hn' hm hm5 he hscale
      apply tensor_offset_minimum e hn hs hr P hp hm.two_le hd hcop herr _ restrict
      rintro d hlt ⟨hd',B,G,Z,E,hP,ha,h,hE⟩
      obtain ⟨q,hq,hbad,hsmall⟩ := many_budget_lower hs hn' hm hm5 he hscale hd' hlt
      have gap := prime_cut_gap e C hc hi hn hm hd' hbad (hq.trans hk) B G Z E (hz Z hP) ha h
      rw [support_energy] at hE
      exact (not_le_of_gt hsmall) (gap.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _)))
    next hu =>
      exact prime_large e C hc hi hn hs hr hm hm5 htwo P hp hz he (lt_of_not_ge hu) restrict

theorem prime_profile (e : I ↪ Entries A) (C : J → V → Prop)
    (hc : ∀ j, Separates e (C j)) (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R)
    (hm : Nat.Prime m) (hm5 : 5 ≤ m) (hk : (m/2)^2 ≤ Fintype.card J)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → ∀ j, (tabulate (C j) Z).rank ≤ R)
    (he : 0 < ε) (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict = primeProfile m s (Fintype.card I) ε := by
  exact prime_profile_half e C hc hi hn hs hr hm hm5 (by omega) P hp hz he restrict

/-- With one reserved coordinate there is a distinct independent
block for every nonempty subset of the remaining coordinates. -/
theorem diagonal_prime_profile (J : Type*) [Fintype J]
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R)
    (hm : Nat.Prime m) (hm5 : 5 ≤ m) (hk : (m/2)^2 ≤ 2^Fintype.card J-1)
    (he : 0 < ε) (restrict : Bool) :
    let T := supportTensor (manyDiagonalWords I J)
    let a := primeProfile m s (Fintype.card I) ε
    tensorMinimum T (CPBound R) m ε restrict = a ∧ tensorMinimum T (EveryCut R) m ε restrict = a := by
  have hcard : (m/2)^2 ≤ Fintype.card (ManyParts J) := by rwa [many_parts_card]
  have h := prime_profile (ε := ε) (manyDiagonalWords I J) manyPartCut (many_part_separates I)
    (many_part_independent I) hn hs hr hm hm5 hcard
  exact ⟨h _ (fun _ hp => hp) (fun _ hp _ => cp_every_cut hp _) he restrict,
    h _ (fun _ hp => cp_every_cut hp) (fun _ hp _ => hp _) he restrict⟩

theorem diagonal_prime_profile_half (J : Type*) [Fintype J]
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R)
    (hm : Nat.Prime m) (hm5 : 5 ≤ m) (hk : (m/2)^2 ≤ 2*(2^Fintype.card J-1))
    (he : 0 < ε) (restrict : Bool) :
    let T := supportTensor (manyDiagonalWords I J)
    let a := primeProfile m s (Fintype.card I) ε
    tensorMinimum T (CPBound R) m ε restrict = a ∧ tensorMinimum T (EveryCut R) m ε restrict = a := by
  have hcard : (m/2)^2 ≤ 2*Fintype.card (ManyParts J) := by rwa [many_parts_card]
  have h := prime_profile_half (ε := ε) (manyDiagonalWords I J) manyPartCut (many_part_separates I)
    (many_part_independent I) hn hs hr hm hm5 hcard
  exact ⟨h _ (fun _ hp => hp) (fun _ hp _ => cp_every_cut hp _) he restrict,
    h _ (fun _ hp => cp_every_cut hp) (fun _ hp _ => hp _) he restrict⟩

end TongWorld.ArithmeticCuts
end
