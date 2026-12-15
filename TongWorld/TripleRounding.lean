import TongWorld.BlockCosts
import TongWorld.HalfBudget
import TongWorld.HalfEndpoint
import TongWorld.OffsetUpper

/-! # Sharp signed rounding for three independent cuts over prime powers -/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m d : ℕ} {ε : ℝ} (e : I ↪ Entries A) (C D W : V → Prop)
    (hc : Separates e C) (hi : IndependentBlock e C D)
    (hj : IndependentBlock e C W) (hk : IndependentBlock e D W)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (hz' : ∀ Z, P Z → (tabulate D Z).rank ≤ R)
    (hz'' : ∀ Z, P Z → (tabulate W Z).rank ≤ R)

include hn hs hr hp in
/-- An offset construction attains the minimum if all smaller
denominators fail, even without the coprimality restriction. -/
theorem tensor_offset_minimum (hm : 2 ≤ m) (hd : 0 < d) (hcop : Nat.Coprime m d)
    (herr : (s:ℝ)*((d:ℝ)-m)^2/(d:ℝ)^2 ≤ ε^2 * Fintype.card I)
    (hlo : ∀ k < d, ¬ TensorFeasible (supportTensor e) P m k ε)
    (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict = d := by
  let S := {k : ℕ | TensorFeasible (supportTensor e) P m k ε ∧
    (restrict = true → Nat.Coprime k m)}
  obtain ⟨hd',B,G,Z,E,hz,ha,h,hE⟩ := support_offset_upper e hn hs hr hm hd hcop (dvd_refl m) herr
  have hmem : d ∈ S := ⟨⟨hd',B,G,Z,E,hp Z hz,ha,h,hE⟩,fun _ => hcop.symm⟩
  exact le_antisymm (Nat.sInf_le hmem) (le_of_not_gt fun hlt =>
    hlo _ hlt (Nat.sInf_mem (show S.Nonempty from ⟨d,hmem⟩)).1)

include hc hi hj hk hn hs hr hp hz hz' hz''

theorem triple_rounding (hm : 3 ≤ m) (hprime : IsPrimePow m) (he : 0 < ε)
    (hu : ((m:ℝ)-2)/2 < Real.sqrt ((s:ℝ)/Fintype.card I)/ε) (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict =
      roundedBudget m s (Fintype.card I) ε false := by
  apply tensor_rounding_of_residues e C hc hn hs hr (by omega) P hp hz he restrict
  rintro d hlt ⟨hd,B,G,Z,E,hP,ha,h,hE⟩ _
  rw [support_energy] at hE
  by_contra hb
  have hl := fun hx => hb (prime_power_sign hprime hd hx)
  have gap := three_cut_gap e C D W hc hi hj hk hn (by omega) hd hl B G Z E
    (hz Z hP) (hz' Z hP) (hz'' Z hP) ha h
  have bound := below_half_budget hs (by omega) hm hd he hu hlt
  have hu' := mul_le_mul_of_nonneg_left hE (sq_nonneg (d:ℝ))
  by_cases h0 : m ∣ d
  · exact (not_le_of_gt (bound.2 h0)) (gap.1.trans hu')
  · exact (not_le_of_gt bound.1) ((gap.2 h0).trans hu')

theorem triple_endpoint (hm : 5 ≤ m) (hprime : IsPrimePow m) (ho : Odd m) (restrict : Bool) :
    let ε := halfEndpoint s (Fintype.card I) m
    tensorMinimum (supportTensor e) P m ε restrict = m-2 ∧
      roundedBudget m s (Fintype.card I) ε false = m-1 := by
  let ε := halfEndpoint s (Fintype.card I) m
  have hm2 : 2 ≤ m := by omega
  obtain ⟨_,_,hround,hcop,heq,hlt⟩ := half_endpoint hs (show 0 < Fintype.card I by omega) hm ho
  refine ⟨?_,hround⟩
  apply tensor_offset_minimum e hn hs hr P hp hm2 (by omega) hcop _ _ restrict
  · have hd2 : 0 < m-2 := by omega
    apply (div_le_iff₀ (by positivity : 0 < ((m-2:ℕ):ℝ)^2)).mpr
    rw [mul_comm _ (((m-2:ℕ):ℝ)^2),heq,Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat]
    exact le_of_eq (by ring)
  intro d hdlt hf
  have lo := identity_integral_lower hm2 (tensor_identity_lower e C hc P hz hn hs hf)
  rw [Fintype.card_fin,Nat.cast_add,add_sub_cancel_right] at lo
  have hlow : (s:ℝ)/(d:ℝ)^2 ≤ ε^2 * Fintype.card I := by rw [hn,Nat.cast_add]; exact lo
  obtain ⟨hd,B,G,Z,E,hP,ha,h,hE⟩ := hf
  have hl : ¬ m ∣ Nat.lcm (d-1) (d+1) := by
    intro hx
    have hle : roundedBudget m s (Fintype.card I) ε false ≤ d :=
      Nat.sInf_le ⟨hd,hlow,(prime_power_sign hprime hd hx).imp_right Or.inl⟩
    rw [hround] at hle
    omega
  have h0 : ¬ m ∣ d := fun hx => (not_le_of_gt (by omega : d < m)) (Nat.le_of_dvd hd hx)
  rw [support_energy] at hE
  have gap := three_cut_gap e C D W hc hi hj hk hn hm2 hd hl B G Z E
    (hz Z hP) (hz' Z hP) (hz'' Z hP) ha h
  exact (not_le_of_gt (hlt d hdlt)) ((gap.2 h0).trans
    (mul_le_mul_of_nonneg_left hE (sq_nonneg _)))

/-- Even for a fixed support and rank budget, the coefficient one half
cannot be decreased if all sufficiently large primes are allowed. -/
theorem triple_threshold_iff (M : ℕ) (c : ℝ) (restrict : Bool) :
    (∀ (m : ℕ) (ε : ℝ), M ≤ m → 3 ≤ m → Nat.Prime m → 0 < ε →
      c*m ≤ Real.sqrt ((s:ℝ)/Fintype.card I)/ε →
      tensorMinimum (supportTensor e) P m ε restrict = roundedBudget m s (Fintype.card I) ε false)
      ↔ 1/2 ≤ c := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hlt
    obtain ⟨p,hM,hm,hp',hc'⟩ := half_budget_prime hlt M
    have ho := hp'.odd_of_ne_two (by omega)
    obtain ⟨he,hu,_⟩ := half_endpoint hs (show 0 < Fintype.card I by omega) hm ho
    have hbad := h p _ hM (by omega) hp' he (hc'.trans_eq hu.symm).le
    obtain ⟨h₁,h₂⟩ := triple_endpoint e C D W hc hi hj hk hn hs hr P hp hz hz' hz''
      hm hp'.isPrimePow ho restrict
    rw [h₁,h₂] at hbad
    omega
  · intro h m ε _ hm hp' he hu
    apply triple_rounding e C D W hc hi hj hk hn hs hr P hp hz hz' hz'' hm hp'.isPrimePow he
    linarith only [hu,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m)]

end TongWorld.ArithmeticCuts
end
