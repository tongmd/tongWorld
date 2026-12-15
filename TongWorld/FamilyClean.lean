import TongWorld.FamilyEnergy

/-! # A diagonal block at small total integral energy -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- If the total energy is below the number of independent blocks, some
block has no off-diagonal error. Its off-diagonal weight can be arbitrary. -/
theorem family_clean {V I J : Type*} {A : V → Type*} [Fintype V]
    [∀ v, Fintype (A v)] [Fintype I] [Fintype J]
    (e : I ↪ Entries A) (C : J → V → Prop) (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (d : ℕ) (F : Entries A → ℤ) (hlt : (∑ x, (F x:ℝ)^2) < Fintype.card J) :
    ∃ a : J, let H := ∑ i, (F (e i):ℝ)^2
             let L := ∑ i, ∑ j, (spliceMatrix e (C a) F i j:ℝ)^2
             H + (d:ℝ)^2 * (L-H) ≤ ∑ x, (F x:ℝ)^2 := by
  let H := ∑ i, (F (e i):ℝ)^2
  let L (a : J) := ∑ i, ∑ j, (spliceMatrix e (C a) F i j:ℝ)^2
  have hdiag (a : J) : H ≤ L a := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.single_le_sum (f := fun j => (spliceMatrix e (C a) F i j:ℝ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa only [spliceMatrix,Matrix.of_apply,splice_self] using h
  have hclean : ∃ a, L a = H := by
    by_contra! hne
    have hstep (a : J) : H + 1 ≤ L a := by
      have hlt' : H < L a := lt_of_le_of_ne (hdiag a) (hne a).symm
      unfold H L at hlt' ⊢
      have hZ : (∑ i, F (e i)^2) < ∑ i, ∑ j, (spliceMatrix e (C a) F i j)^2 := by
        exact_mod_cast hlt'
      exact_mod_cast Int.add_one_le_iff.mpr hZ
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hstep a
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
    have htotal := splice_family_energy e C hc hi (fun x => (F x:ℝ))
    change (∑ a, L a) + H ≤ (∑ x, (F x:ℝ)^2) + (Fintype.card J:ℝ)*H at htotal
    have h0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h0,hsum,htotal,hlt]
  obtain ⟨a,ha⟩ := hclean
  refine ⟨a,?_⟩
  change H + (d:ℝ)^2 * (L a - H) ≤ _
  rw [ha,sub_self,mul_zero,add_zero]
  unfold H
  rw [← Finset.sum_image (f := fun x => (F x:ℝ)^2) e.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

end TongWorld.ArithmeticCuts
