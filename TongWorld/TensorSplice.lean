import TongWorld.TensorAsymptotics

/-! # Localization of a minimum-energy residual

Splicing two words along a separating cut embeds the identity block.
When the grid energy is below s + 1, no error is possible off this block.
This argument applies to each separating cut of the same tensor.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical
variable {V I : Type*} {A : V → Type*} (e : I ↪ Entries A) (C : V → Prop)

def splice (p : I × I) : Entries A :=
  (Equiv.piEquivPiSubtypeProd C A).symm
    (((Equiv.piEquivPiSubtypeProd C A) (e p.1)).1,
      ((Equiv.piEquivPiSubtypeProd C A) (e p.2)).2)

theorem splice_self (i : I) : splice e C (i,i) = e i := by
  exact (Equiv.piEquivPiSubtypeProd C A).symm_apply_apply _

theorem splice_injective (hs : Separates e C) : Function.Injective (splice e C) := by
  intro p q h
  have he := (Equiv.piEquivPiSubtypeProd C A).symm.injective h
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext (hs.1 h₁) (hs.2 h₂)

theorem splice_support (hs : Separates e C) (i j : I) :
    supportTensor e (splice e C (i,j)) = (1 : Matrix I I ℝ) i j := by
  rw [supportTensor, Matrix.one_apply]
  have he : splice e C (i,j) ∈ Set.range e ↔ i = j := by
    constructor
    · rintro ⟨k,hk⟩
      have h := splice_injective e C hs ((splice_self e C k).trans hk)
      exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
    · rintro rfl
      exact ⟨i,(splice_self e C i).symm⟩
  simp only [he]

def spliceMatrix {α : Type*} (Z : Entries A → α) : Matrix I I α :=
  Matrix.of fun i j => Z (splice e C (i,j))

variable [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m d : ℕ}

theorem splice_rank (Z : Entries A → ℝ) :
    (spliceMatrix e C Z).rank ≤ (tabulate C Z).rank :=
  rank_selection_le (tabulate C Z)
    (fun i => ((Equiv.piEquivPiSubtypeProd C A) (e i)).1)
    (fun i => ((Equiv.piEquivPiSubtypeProd C A) (e i)).2)

omit [∀ v, Fintype (A v)] in
theorem splice_energy (hc : Separates e C) (E : Entries A → ℝ) :
    (∑ i, ∑ j, (spliceMatrix e C E i j)^2) =
      ∑ x ∈ Finset.univ.image (splice e C), E x ^ 2 := by
  rw [Finset.sum_image (splice_injective e C hc).injOn,Fintype.sum_prod_type]
  rfl

theorem splice_localization (hc : Separates e C)
    (hn : Fintype.card I = s + R) (hm : 2 ≤ m) (hd : 0 < d)
    (B G : Entries A → ℤ) (Z E : Entries A → ℝ) (hz : (tabulate C Z).rank ≤ R)
    (ha : ∀ x, Z x = (B x:ℝ)/d)
    (h : ∀ x, Z x + (m:ℝ)*G x + E x = supportTensor e x)
    (hu : (d:ℝ)^2 * (∑ x, E x ^ 2) < s + 1) (x : Entries A) (hx : E x ≠ 0) :
    x ∈ Set.range (splice e C) := by
  have he := identity_integral_energy hm hd (spliceMatrix e C B) (spliceMatrix e C G)
    (spliceMatrix e C Z) (spliceMatrix e C E) ((splice_rank e C Z).trans hz)
    (fun i j => ha _) (fun i j => (h _).trans (splice_support e C hc i j))
  rw [hn,Nat.cast_add,add_sub_cancel_right,div_le_iff₀ (by positivity),splice_energy e C hc E] at he
  let S := Finset.univ.image (splice e C)
  by_contra hmiss
  have hout : x ∉ S := by simpa [S,Set.mem_range] using hmiss
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => E y ^ 2)
    (Finset.subset_univ (insert x S)) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_insert hout] at hsub
  have hg : ∃ a : ℤ, (d:ℝ)*E x = (a:ℝ) := by
    refine ⟨(d:ℤ)*((if x ∈ Set.range e then 1 else 0 : ℤ) - (m:ℤ)*G x) - B x,?_⟩
    have h' := h x
    rw [ha,supportTensor] at h'
    have hd' : (d:ℝ) ≠ 0 := by positivity
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,apply_ite Int.cast,
      Int.cast_one,Int.cast_zero]
    by_cases hy : x ∈ Set.range e
    · rw [if_pos hy] at h' ⊢
      field_simp at h'
      linarith only [h']
    · rw [if_neg hy] at h' ⊢
      field_simp at h'
      linarith only [h']
  obtain ⟨a,hg⟩ := hg
  have ha0 : a ≠ 0 := by
    intro heq
    rw [heq,Int.cast_zero] at hg
    exact mul_ne_zero (by positivity) hx hg
  have ha1 : 1 ≤ (d:ℝ)^2 * E x ^ 2 := by
    rw [← mul_pow,hg,one_le_sq_iff_one_le_abs]
    exact_mod_cast Int.one_le_abs ha0
  change (s:ℝ) ≤ (∑ x ∈ S, E x^2) * (d:ℝ)^2 at he
  linarith only [hu,ha1,he,mul_le_mul_of_nonneg_left hsub (sq_nonneg (d:ℝ))]

end TongWorld.ArithmeticCuts
end
