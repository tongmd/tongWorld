import TongWorld.TensorRounding

/-! # Signed rounding from a family of separating cuts

Each off-diagonal point of one reference block can be excluded by a
different constrained block. No single pair needs disjoint off-diagonals.
-/

namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m : ℕ} {ε : ℝ}
    (e : I ↪ Entries A) (C : V → Prop) (hc : Separates e C)
    (hn : Fintype.card I = s + R) (hs : 0 < s) (hr : s ≤ R) (hm : 2 ≤ m)
    (P : (Entries A → ℝ) → Prop)
    (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (he : 0 < ε)

include hc hn hs hr hm hp hz he

/-- In the first energy window every nonzero residual must belong to all
constrained separating blocks. This rules out the zero residue if their
intersection contains no off-diagonal point of the reference block. -/
theorem family_rounding_window
    (hsmall : ∀ d < roundedBudget m s (Fintype.card I) ε false,
      (d:ℝ)^2 * (ε^2*Fintype.card I) < s+1)
    (restrict : Bool)
    (hexclude : ∀ i j, i ≠ j → ∃ D, Separates e D ∧
      (∀ Z, P Z → (tabulate D Z).rank ≤ R) ∧ splice e C (i,j) ∉ Set.range (splice e D)) :
    tensorMinimum (supportTensor e) P m ε restrict =
      roundedBudget m s (Fintype.card I) ε false := by
  apply tensor_rounding_of_residues e C hc hn hs hr hm P hp hz he restrict
  intro d hd' hf _
  obtain ⟨hd,B,G,Z,E,hP,ha,h,hE⟩ := hf
  rw [support_energy] at hE
  have ht := (mul_le_mul_of_nonneg_left hE (sq_nonneg (d:ℝ))).trans_lt (hsmall d hd')
  rcases splice_residue e C hc hn hs hm hd B G Z E (hz Z hP) ha h ht with h1|h2|⟨_,i,j,hij,hne⟩
  · exact Or.inl h1
  · exact Or.inr h2
  obtain ⟨D,hsep,hrank,hmiss⟩ := hexclude i j hij
  exact (hmiss (splice_localization e D hsep hn hm hd B G Z E (hrank Z hP) ha h ht _ hne)).elim

/-- An explicit precision condition ensuring the common energy window. -/
theorem family_rounding
    (hu : (2*(s:ℝ)+1)*m ≤ Real.sqrt ((s:ℝ)/Fintype.card I) / ε)
    (restrict : Bool)
    (hexclude : ∀ i j, i ≠ j → ∃ D, Separates e D ∧
      (∀ Z, P Z → (tabulate D Z).rank ≤ R) ∧ splice e C (i,j) ∉ Set.range (splice e D)) :
    tensorMinimum (supportTensor e) P m ε restrict =
      roundedBudget m s (Fintype.card I) ε false := by
  exact family_rounding_window e C hc hn hs hr hm P hp hz he
    (fun _ hd => below_rounded_energy hm hs (by omega) he hu hd) restrict hexclude

end TongWorld.ArithmeticCuts
