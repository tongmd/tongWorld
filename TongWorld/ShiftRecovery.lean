import TongWorld.ShiftLimit

/-! # A higher order reaches both equal targets in the shift obstruction -/

namespace TongWorld.ArithmeticCuts.Pencil.ShiftLimit
open Module TriCut

variable {n t l a b : ℕ}

private theorem mono_mul (K : Type*) [Field K] (h : a+b < n) :
    prod (mono n K a) (mono n K b) = mono n K (a+b) := by
  funext j
  by_cases hj : j.val < a
  · rw [prod_tail (mono_order K (by omega : a<n)).1 (mono_order K (by omega : b<n)).1
      j (by omega)]
    simp [mono,show j.val ≠ a+b by omega]
  rw [←atN_fin (prod (mono n K a) (mono n K b)) j,
    atN_shift (b:=a) _ j.isLt (by omega),atN_mono K (by omega)]
  simp only [mono,show j.val-a=b ↔ j.val=a+b by omega]

/-- Multipliers of orders 0 and l-3 through l-1 supply the missing positions. -/
theorem higher_reaches (K : Type*) [Field K] (hn : n = t+2*l+6) (hl : 7 ≤ l) :
    Reaches (target n t l K) (mono n K (t+3))
      (mono n K (t+l+6) + mono n K (n-4)) 5 := by
  let f := mono n K (t+3)
  let g := mono n K (t+l+6) + mono n K (n-4)
  let S := target n t l K
  let W := S ⊔ (S.comap (prod f)).map (prod g)
  have mem (j : ℕ) (h : j = t+3 ∨ (t+l ≤ j ∧ j+5 ≤ n)) : mono n K j ∈ S := by
    intro i hi
    exact if_neg (by omega)
  have hm (v : V n K) (hv : prod f v ∈ S) : prod g v ∈ W :=
    Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
  apply reach_pivots
  intro j hj
  apply pivot_order.mpr
  refine ⟨mono n K j.val,?_,mono_order K j.isLt⟩
  change mono n K j.val ∈ W
  by_cases h5 : j.val = n-5
  · exact Submodule.mem_sup_left (mem _ (by omega))
  by_cases h4 : j.val = n-4
  · have hf : prod f (mono n K 0) ∈ S := by
      rw [prod_comm,mono_zero]
      exact mem _ (.inl rfl)
    have hg := hm _ hf
    rw [prod_comm,mono_zero] at hg
    have ha : mono n K (t+l+6) ∈ W := Submodule.mem_sup_left (mem _ (by omega))
    rw [h4]
    exact (W.add_mem_iff_right ha).mp hg
  let r := j.val-(t+l+6)
  have hr : l-3 ≤ r ∧ r ≤ l-1 ∧ t+l+6+r=j.val := by dsimp [r]; omega
  have hf : prod f (mono n K r) ∈ S := by
    dsimp only [f]
    rw [mono_mul K (by omega)]
    exact mem _ (by omega)
  have hg := hm _ hf
  dsimp only [g] at hg
  rw [map_add,LinearMap.add_apply,mono_mul K (by omega),hr.2.2,
    kill (by omega) (mono_order K (by omega : n-4<n)).1
      (mono_order K (by omega : r<n)).1,add_zero] at hg
  exact hg

theorem recovery_tail (K : Type*) [Field K] (hn : n = t+2*l+6) (hl : 7 ≤ l) :
    ∃ f g : V n K, f ∈ source n t l K ∧ g ∈ source n t l K ∧
      AtOrder f (t+3) ∧ g ∈ tail n K (t+3) ∧ Reaches (target n t l K) f g 5 := by
  refine ⟨_,_,?_,?_,mono_order K (by omega),?_,higher_reaches K hn hl⟩
  · intro i hi
    exact if_neg (by omega)
  · intro i hi
    simp [mono,show i.val ≠ t+l+6 by omega,show i.val ≠ n-4 by omega]
  · intro i hi
    simp [mono,show i.val ≠ t+l+6 by omega,show i.val ≠ n-4 by omega]

theorem recovery (K : Type*) [Field K] (hn : n = t+2*l+6) (hl : 7 ≤ l) :
    ∃ f g : V n K, f ∈ source n t l K ∧ g ∈ source n t l K ∧
      AtOrder f (t+3) ∧ Reaches (target n t l K) f g 5 := by
  obtain ⟨f,g,hf,hg,ho,_,hr⟩ := recovery_tail K hn hl
  exact ⟨f,g,hf,hg,ho,hr⟩

end TongWorld.ArithmeticCuts.Pencil.ShiftLimit
