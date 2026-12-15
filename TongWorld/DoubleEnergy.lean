import TongWorld.ResidueRank
import TongWorld.RowEnergy
import TongWorld.BlockOverlap
import TongWorld.DoubleBudget

/-! # An energy gap on two separating cuts

If the constrained blocks meet only along the support, a denominator
outside the two signed classes costs at least twice the integral lower
bound. There is no coprimality or small-error assumption in the gap.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m d : ℕ} {ε : ℝ} (e : I ↪ Entries A) (C D : V → Prop)
    (hc : Separates e C) (hi : IndependentBlock e C D)
    (hn : Fintype.card I = s + R) (hm : 2 ≤ m)

include hn hm in
theorem bad_residue_energy [DecidableEq I] (hd : 0 < d)
    (hb : ¬ ((m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1))
    (B G : Matrix I I ℤ) (Z E : Matrix I I ℝ) (hz : Z.rank ≤ R)
    (ha : ∀ i j, Z i j = (B i j:ℝ) / d)
    (h : ∀ i j, Z i j + (m:ℝ)*G i j + E i j = (1 : Matrix I I ℝ) i j) :
    2 * (s:ℝ) + (d:ℝ)^2 * (∑ i, E i i ^ 2) ≤
      2 * ((d:ℝ)^2 * (∑ i, ∑ j, E i j ^ 2)) := by
  have grid (i j : I) : ∃ k : ℤ, (d:ℝ)*E i j = k := by
    refine ⟨(d:ℤ)*((1 : Matrix I I ℤ) i j - (m:ℤ)*G i j) - B i j,?_⟩
    have he : E i j = (1 : Matrix I I ℝ) i j - (m:ℝ)*G i j - (B i j:ℝ)/d := by
      rw [← ha]
      linarith only [h i j]
    rw [he]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Matrix.one_apply,
      apply_ite Int.cast,Int.cast_one,Int.cast_zero]
    field_simp
    ring
  apply sign_row_energy hn hd E grid
  intro σ hs
  refine residue_rows_rank hm σ ?_ G Z E hz h
  intro hdiv
  apply hb
  rcases hs with rfl|rfl
  · exact Or.inl hdiv
  · exact Or.inr (by simpa using hdiv)

include hn hm hc hi in
theorem two_cut_energy_gap (hd : 0 < d)
    (hb : ¬ ((m:ℤ) ∣ (d:ℤ)-1 ∨ (m:ℤ) ∣ (d:ℤ)+1))
    (B G : Entries A → ℤ) (Z E : Entries A → ℝ)
    (hz : (tabulate C Z).rank ≤ R) (hz' : (tabulate D Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x) :
    2 * (s:ℝ) ≤ (d:ℝ)^2 * ∑ x, E x ^ 2 := by
  have block (W : V → Prop) (hw : Separates e W) (hr : (tabulate W Z).rank ≤ R) :
      2 * (s:ℝ) + (d:ℝ)^2 * (∑ i, E (e i) ^ 2) ≤
        2 * ((d:ℝ)^2 * (∑ i, ∑ j, (spliceMatrix e W E i j)^2)) := by
    have hw' := bad_residue_energy hn hm hd hb (spliceMatrix e W B) (spliceMatrix e W G)
      (spliceMatrix e W Z) (spliceMatrix e W E) ((splice_rank e W Z).trans hr)
      (fun i j => ha _) (fun i j => (h _).trans (splice_support e W hw i j))
    simpa only [spliceMatrix,Matrix.of_apply,splice_self] using hw'
  have hpair := mul_le_mul_of_nonneg_left (splice_pair_energy e C D hc hi E) (sq_nonneg (d:ℝ))
  linarith only [block C hc hz, block D hi.1 hz', hpair]

include hn hm hc hi in
/-- Uniform exact rounding for a pair of separating cuts. -/
theorem two_cut_exact_rounding (hs : 0 < s) (hr : s ≤ R)
    (P : (Entries A → ℝ) → Prop) (hp : ∀ Z, CPBound R Z → P Z)
    (hz : ∀ Z, P Z → (tabulate C Z).rank ≤ R)
    (hz' : ∀ Z, P Z → (tabulate D Z).rank ≤ R) (he : 0 < ε)
    (hu : 3 * (m:ℝ) / Real.sqrt 2 ≤ Real.sqrt ((s:ℝ)/Fintype.card I) / ε)
    (restrict : Bool) :
    tensorMinimum (supportTensor e) P m ε restrict =
      roundedBudget m s (Fintype.card I) ε false := by
  apply tensor_rounding_of_residues e C hc hn hs hr hm P hp hz he restrict
  rintro d hlt ⟨hd,B,G,Z,E,hP,ha,h,hE⟩ _
  rw [support_energy] at hE
  by_contra hb
  have gap := two_cut_energy_gap e C D hc hi hn hm hd hb B G Z E (hz Z hP) (hz' Z hP) ha h
  exact (not_le_of_gt (below_rounded_optimal hm hs (by omega) he hu hlt))
    (gap.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _)))

end TongWorld.ArithmeticCuts
end
