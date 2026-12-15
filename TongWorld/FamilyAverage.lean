import TongWorld.FamilyEnergy

/-! # Selecting a separating block by its off-diagonal energy -/

namespace TongWorld.ArithmeticCuts
open scoped Classical

/-- Among at least d² independent blocks, a least-energy block has at
most a 1/d² share of the energy outside the common diagonal. -/
theorem family_average {V I J : Type*} {A : V → Type*} [Fintype V]
    [∀ v, Fintype (A v)] [Fintype I] [Fintype J] {d : ℕ}
    (e : I ↪ Entries A) (C : J → V → Prop) (hc : ∀ j, Separates e (C j))
    (hi : ∀ a b, a ≠ b → IndependentBlock e (C a) (C b))
    (hd : 0 < d) (hk : d^2 ≤ Fintype.card J) (F : Entries A → ℤ) :
    ∃ a : J, let H := ∑ i, (F (e i):ℝ)^2
             let L := ∑ i, ∑ j, (spliceMatrix e (C a) F i j:ℝ)^2
             H + (d:ℝ)^2 * (L-H) ≤ ∑ x, (F x:ℝ)^2 := by
  let E (x : Entries A) := (F x:ℝ)
  let H := ∑ i, E (e i)^2
  let L (b : J) := ∑ i, ∑ j, (spliceMatrix e (C b) E i j)^2
  letI : Nonempty J := Fintype.card_pos_iff.mp ((pow_pos hd 2).trans_le hk)
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
  have hmin := Finset.sum_le_sum ha
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hmin
  have hdiag : H ≤ L a := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.single_le_sum (f := fun j => (spliceMatrix e (C a) E i j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa only [spliceMatrix,Matrix.of_apply,splice_self] using h
  have hcard : (d:ℝ)^2 ≤ Fintype.card J := by exact_mod_cast hk
  have htotal := splice_family_energy e C hc hi E
  change (∑ b, L b) + H ≤ (∑ x, E x^2) + (Fintype.card J:ℝ)*H at htotal
  refine ⟨a,?_⟩
  change H + (d:ℝ)^2 * (L a - H) ≤ ∑ x, E x^2
  linarith only [hmin,htotal,mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr hdiag)]

end TongWorld.ArithmeticCuts
