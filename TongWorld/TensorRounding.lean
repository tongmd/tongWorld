import TongWorld.TensorSplice
import TongWorld.TensorSignedUpper
import TongWorld.SaturatedResidue
import TongWorld.RoundBudget

/-! # Exact rounding under compatible separating cuts

One separating cut suffices for the coprime version. With no condition
on the denominator a second cut can exclude the extra zero residue class.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m d : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (C : V → Prop) (hc : Separates e C)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)

include hc hn hs hm in
/-- If a denominator in the first energy interval is not a signed unit,
an off-support error must survive in every constrained separating block. -/
theorem splice_residue (hd : 0 < d)
    (B G : Entries A → ℤ) (Z E : Entries A → ℝ) (hz : (tabulate C Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x)
    (hu : (d:ℝ)^2 * (∑ x, E x ^ 2) < s + 1) :
    (m:ℤ) ∣ (d:ℤ) - 1 ∨ (m:ℤ) ∣ (d:ℤ) + 1 ∨
      (m ∣ d ∧ ∃ i j, i ≠ j ∧ E (splice e C (i,j)) ≠ 0) := by
  refine saturated_residue hn hs hm hd (spliceMatrix e C B) (spliceMatrix e C G)
    (spliceMatrix e C Z) (spliceMatrix e C E) ((splice_rank e C Z).trans hz)
    (fun i j => ha _) (fun i j => (h _).trans (splice_support e C hc i j)) ?_
  rw [splice_energy e C hc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
    (sq_nonneg _)) hu

/-- A second separating cut whose identity block intersects the first
only on the support of the target. -/
def IndependentBlock (e : I ↪ Entries A) (C D : V → Prop) : Prop :=
  Separates e D ∧ ∀ i j k l, splice e C (i,j) = splice e D (k,l) → i = j

include hc hn hs hr hm in
theorem tensor_rounding_of_residues
    (P : (Entries A → ℝ) → Prop)
    (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (he : 0 < ε) (restrict : Bool)
    (hres : ∀ d < roundedBudget m s (Fintype.card I) ε false,
      TensorFeasible (supportTensor e) P m d ε → (restrict = true → Nat.Coprime d m) →
        (m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1) :
    tensorMinimum (supportTensor e) P m ε restrict =
      roundedBudget m s (Fintype.card I) ε false := by
  let D := roundedBudget m s (Fintype.card I) ε false
  have hn' : 0 < Fintype.card I := by omega
  have hgood : TensorFeasible (supportTensor e) P m D ε ∧ (restrict = true → Nat.Coprime D m) := by
    obtain ⟨hd,herr,hres⟩ := roundedBudget_spec hm hs hn' he false
    have hsign : (m:ℤ) ∣ (D:ℤ)-1 ∨ (m:ℤ) ∣ (D:ℤ)+1 := by simpa [D] using hres
    obtain ⟨h₁,B,G,Z,E,h₂,h₃,h₄,h₅⟩ := support_signed_upper e hn hs hr hm hd hsign herr
    exact ⟨⟨h₁,B,G,Z,E,hp Z h₂,h₃,h₄,h₅⟩,fun _ => signed_coprime hsign⟩
  let S := {d : ℕ | TensorFeasible (supportTensor e) P m d ε ∧ (restrict = true → Nat.Coprime d m)}
  have hmem : D ∈ S := hgood
  change sInf S = D
  refine le_antisymm (Nat.sInf_le hmem) (le_of_not_gt ?_)
  intro hd'
  obtain ⟨hf,hcop⟩ := (Nat.sInf_mem (show S.Nonempty from ⟨D,hmem⟩))
  have lo := identity_integral_lower hm (tensor_identity_lower e C hc P hz hn hs hf)
  rw [Fintype.card_fin, Nat.cast_add, add_sub_cancel_right] at lo
  have lo' : (s:ℝ)/((sInf S : ℕ):ℝ)^2 ≤ ε^2 * Fintype.card I := by
    rw [hn, Nat.cast_add]
    exact lo
  have hsign := hres _ hd' hf hcop
  apply not_le_of_gt hd'
  unfold D roundedBudget
  apply Nat.sInf_le
  exact ⟨hf.1,lo',hsign.imp_right Or.inl⟩

include hc hn hs hr hm in
theorem tensor_rounding_window
    (P : (Entries A → ℝ) → Prop)
    (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (he : 0 < ε) (hsmall : ∀ d < roundedBudget m s (Fintype.card I) ε false,
      (d:ℝ)^2 * (ε^2*Fintype.card I) < s+1)
    (restrict : Bool) (hlock : restrict = true ∨
      ∃ D, IndependentBlock e C D ∧ ∀ Z, P Z → (tabulate D Z).rank ≤ R) :
    tensorMinimum (supportTensor e) P m ε restrict =
      roundedBudget m s (Fintype.card I) ε false := by
  apply tensor_rounding_of_residues e C hc hn hs hr hm P hp hz he restrict
  intro d hd' hf hcop
  obtain ⟨hd,B,G,Z,E,hP,ha,h,hE⟩ := hf
  rw [support_energy] at hE
  have ht := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hE (sq_nonneg (d:ℝ)))
    (hsmall d hd')
  have hsign : (m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1 := by
    rcases splice_residue e C hc hn hs hm hd B G Z E (hz Z hP) ha h ht with h1|h2|⟨h0,i,j,hij,hne⟩
    · exact Or.inl h1
    · exact Or.inr h2
    exfalso
    rcases hlock with hlock|⟨D',⟨hsep,hdis⟩,hz'⟩
    · have h1 := Nat.eq_one_of_dvd_coprimes (hcop hlock) h0 (dvd_refl m)
      omega
    obtain ⟨⟨k,l⟩,heq⟩ := splice_localization e D' hsep hn hm hd B G Z E (hz' Z hP) ha h ht _ hne
    exact hij (hdis i j k l heq.symm)
  exact hsign

include hc hn hs hr hm in
theorem tensor_exact_rounding
    (P : (Entries A → ℝ) → Prop)
    (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (he : 0 < ε) (hu : (2*(s:ℝ)+1)*m ≤ Real.sqrt ((s:ℝ)/Fintype.card I) / ε)
    (restrict : Bool) (hlock : restrict = true ∨
      ∃ D, IndependentBlock e C D ∧ ∀ Z, P Z → (tabulate D Z).rank ≤ R) :
    tensorMinimum (supportTensor e) P m ε restrict =
      roundedBudget m s (Fintype.card I) ε false := by
  exact tensor_rounding_window e C hc hn hs hr hm P hp hz he
    (fun _ hd => below_rounded_energy hm hs (by omega) he hu hd) restrict hlock

end TongWorld.ArithmeticCuts
end
