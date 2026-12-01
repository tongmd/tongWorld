import TongWorld.Causal

/-! # Order-theoretic classification of the two null families -/
namespace TongWorld
open Set

private def RectangleChain (a b : ℝ × ℝ) : Prop :=
  ∀ p q : ℝ × ℝ, a ≤ p → p ≤ b → a ≤ q → q ≤ b → p ≤ q ∨ q ≤ p

private theorem rectangleChain_iff (a b : ℝ × ℝ) (hab : a ≤ b) :
    RectangleChain a b ↔ a.1 = b.1 ∨ a.2 = b.2 := by
  constructor
  · intro h
    have h' := h (a.1,b.2) (b.1,a.2) ⟨le_rfl,hab.2⟩ ⟨hab.1,le_rfl⟩
      ⟨hab.1,le_rfl⟩ ⟨le_rfl,hab.2⟩
    rcases h' with h' | h'
    · exact Or.inr (le_antisymm hab.2 h'.2)
    · exact Or.inl (le_antisymm hab.1 h'.1)
  · rintro (ha | hb) p q hap hpb haq hqb
    · have hp : p.1 = a.1 := by have := hpb.1; rw [← ha] at this; exact le_antisymm this hap.1
      have hq : q.1 = a.1 := by have := hqb.1; rw [← ha] at this; exact le_antisymm this haq.1
      rcases le_total p.2 q.2 with h | h
      · exact Or.inl ⟨by rw [hp,hq],h⟩
      · exact Or.inr ⟨by rw [hp,hq],h⟩
    · have hp : p.2 = a.2 := by have := hpb.2; rw [← hb] at this; exact le_antisymm this hap.2
      have hq : q.2 = a.2 := by have := hqb.2; rw [← hb] at this; exact le_antisymm this haq.2
      rcases le_total p.1 q.1 with h | h
      · exact Or.inl ⟨h,by rw [hp,hq]⟩
      · exact Or.inr ⟨h,by rw [hp,hq]⟩

private theorem rectangleChain_map (F : (ℝ × ℝ) ≃o (ℝ × ℝ))
    (a b : ℝ × ℝ) (h : RectangleChain a b) : RectangleChain (F a) (F b) := by
  intro p q hap hpb haq hqb
  have h' := h (F.symm p) (F.symm q)
    (by simpa using F.symm.monotone hap) (by simpa using F.symm.monotone hpb)
    (by simpa using F.symm.monotone haq) (by simpa using F.symm.monotone hqb)
  rcases h' with h' | h'
  · exact Or.inl (by simpa using F.monotone h')
  · exact Or.inr (by simpa using F.monotone h')

/-- Sharing one null coordinate is characterized solely by causal order.
Consequently every order automorphism preserves null-related pairs. -/
theorem orderIso_preserves_null_relation (F : (ℝ × ℝ) ≃o (ℝ × ℝ))
    (a b : ℝ × ℝ) (h : a.1 = b.1 ∨ a.2 = b.2) :
    (F a).1 = (F b).1 ∨ (F a).2 = (F b).2 := by
  have hcomp : a ≤ b ∨ b ≤ a := by
    rcases h with h | h
    · rcases le_total a.2 b.2 with h' | h'
      · exact Or.inl ⟨h.le,h'⟩
      · exact Or.inr ⟨h.symm.le,h'⟩
    · rcases le_total a.1 b.1 with h' | h'
      · exact Or.inl ⟨h',h.le⟩
      · exact Or.inr ⟨h',h.symm.le⟩
  rcases hcomp with hab | hba
  · exact (rectangleChain_iff _ _ (F.monotone hab)).mp
      (rectangleChain_map F a b ((rectangleChain_iff a b hab).mpr h))
  · have h' : b.1 = a.1 ∨ b.2 = a.2 := h.elim (fun x => Or.inl x.symm) (fun x => Or.inr x.symm)
    have hh := (rectangleChain_iff _ _ (F.monotone hba)).mp
      (rectangleChain_map F b a ((rectangleChain_iff b a hba).mpr h'))
    exact hh.elim (fun x => Or.inl x.symm) (fun x => Or.inr x.symm)

private theorem null_line_rigid (f : ℝ → ℝ × ℝ)
    (hi : Function.Injective f)
    (hn : ∀ x y, (f x).1 = (f y).1 ∨ (f x).2 = (f y).2) :
    (∀ x, (f x).1 = (f 0).1) ∨ (∀ x, (f x).2 = (f 0).2) := by
  have hne : f 0 ≠ f 1 := fun h => zero_ne_one (hi h)
  rcases hn 0 1 with h1 | h2
  · have hd : (f 0).2 ≠ (f 1).2 := fun h => hne (Prod.ext h1 h)
    left
    intro x
    rcases hn x 0 with hx | hx
    · exact hx
    rcases hn x 1 with hy | hy
    · exact hy.trans h1.symm
    exact (hd (hx.symm.trans hy)).elim
  · have hd : (f 0).1 ≠ (f 1).1 := fun h => hne (Prod.ext h h2)
    right
    intro x
    rcases hn x 0 with hx | hx
    · rcases hn x 1 with hy | hy
      · exact (hd (hx.symm.trans hy)).elim
      · exact hy.trans h2.symm
    · exact hx

/-- Every complete horizontal null line maps into exactly one null family;
this local-family statement is derived from the order isomorphism itself. -/
theorem orderIso_horizontal_null_line (F : (ℝ × ℝ) ≃o (ℝ × ℝ)) (y : ℝ) :
    (∀ x, (F (x,y)).1 = (F (0,y)).1) ∨
    (∀ x, (F (x,y)).2 = (F (0,y)).2) := by
  apply null_line_rigid (fun x => F (x,y))
  · intro x z h
    exact congrArg Prod.fst (F.injective h)
  · intro x z
    exact orderIso_preserves_null_relation F (x,y) (z,y) (Or.inr rfl)

private theorem horizontal_line_onto (F : (ℝ × ℝ) ≃o (ℝ × ℝ)) (y : ℝ)
    (h : ∀ x, (F (x,y)).2 = (F (0,y)).2) (u : ℝ) :
    ∃ x, F (x,y) = (u,(F (0,y)).2) := by
  let z := F.symm (u,(F (0,y)).2)
  have h₀ := orderIso_preserves_null_relation F.symm (u,(F (0,y)).2) (F (0,y)) (Or.inr rfl)
  have h₁ := orderIso_preserves_null_relation F.symm (u,(F (0,y)).2) (F (1,y)) (Or.inr (h 1).symm)
  simp only [F.symm_apply_apply] at h₀ h₁
  change z.1 = 0 ∨ z.2 = y at h₀
  change z.1 = 1 ∨ z.2 = y at h₁
  have hz : z.2 = y := by
    rcases h₀ with h₀ | h₀
    · rcases h₁ with h₁ | h₁
      · linarith
      · exact h₁
    · exact h₀
  refine ⟨z.1, ?_⟩
  have he : (z.1,y) = z := Prod.ext rfl hz.symm
  rw [he]
  exact F.apply_symm_apply _

private theorem vertical_line_onto (F : (ℝ × ℝ) ≃o (ℝ × ℝ)) (y : ℝ)
    (h : ∀ x, (F (x,y)).1 = (F (0,y)).1) (v : ℝ) :
    ∃ x, F (x,y) = ((F (0,y)).1,v) := by
  let z := F.symm ((F (0,y)).1,v)
  have h₀ := orderIso_preserves_null_relation F.symm ((F (0,y)).1,v) (F (0,y)) (Or.inl rfl)
  have h₁ := orderIso_preserves_null_relation F.symm ((F (0,y)).1,v) (F (1,y)) (Or.inl (h 1).symm)
  simp only [F.symm_apply_apply] at h₀ h₁
  change z.1 = 0 ∨ z.2 = y at h₀
  change z.1 = 1 ∨ z.2 = y at h₁
  have hz : z.2 = y := by
    rcases h₀ with h₀ | h₀
    · rcases h₁ with h₁ | h₁
      · linarith
      · exact h₁
    · exact h₀
  refine ⟨z.1, ?_⟩
  have he : (z.1,y) = z := Prod.ext rfl hz.symm
  rw [he]
  exact F.apply_symm_apply _

private theorem horizontal_family_global (F : (ℝ × ℝ) ≃o (ℝ × ℝ))
    (h : ∀ x, (F (x,0)).2 = (F (0,0)).2) :
    ∀ y x, (F (x,y)).2 = (F (0,y)).2 := by
  intro y
  by_cases hy : y = 0
  · simpa [hy] using h
  rcases orderIso_horizontal_null_line F y with hv | hh
  · obtain ⟨a,ha⟩ := horizontal_line_onto F 0 h (F (0,y)).1
    obtain ⟨b,hb⟩ := vertical_line_onto F y hv (F (0,0)).2
    have he : (a,0) = (b,y) := F.injective (ha.trans hb.symm)
    exact (hy (congrArg Prod.snd he).symm).elim
  · exact hh

private theorem horizontal_separation (F : (ℝ × ℝ) ≃o (ℝ × ℝ))
    (h : ∀ x, (F (x,0)).2 = (F (0,0)).2) :
    ∃ f g : ℝ ≃o ℝ, ∀ x y, F (x,y) = (f x,g y) := by
  have hall := horizontal_family_global F h
  have hgi : Function.Injective (fun y => (F (0,y)).2) := by
    intro y z hyz
    obtain ⟨a,ha⟩ := horizontal_line_onto F z (hall z) (F (0,y)).1
    have he : F (0,y) = F (a,z) := by rw [ha]; exact Prod.ext rfl hyz
    exact congrArg Prod.snd (F.injective he)
  have hfirst (x y : ℝ) : (F (x,y)).1 = (F (x,0)).1 := by
    rcases orderIso_preserves_null_relation F (x,y) (x,0) (Or.inl rfl) with hx | hy
    · exact hx
    · rw [hall y x, h x] at hy
      have he := hgi hy
      simp [he]
  have he (x y : ℝ) : F (x,y) = ((F (x,0)).1,(F (0,y)).2) :=
    Prod.ext (hfirst x y) (hall y x)
  have hfi : Function.Injective (fun x => (F (x,0)).1) := by
    intro x z hxz
    have hf : F (x,0) = F (z,0) := Prod.ext hxz ((h x).trans (h z).symm)
    exact congrArg Prod.fst (F.injective hf)
  have hfs : Function.Surjective (fun x => (F (x,0)).1) := by
    intro u
    obtain ⟨x,hx⟩ := horizontal_line_onto F 0 h u
    exact ⟨x, congrArg Prod.fst hx⟩
  have hgs : Function.Surjective (fun y => (F (0,y)).2) := by
    intro v
    obtain ⟨p,hp⟩ := F.surjective (0,v)
    refine ⟨p.2, ?_⟩
    have := congrArg Prod.snd hp
    simpa [he p.1 p.2] using this
  let f : ℝ ≃o ℝ :=
    { Equiv.ofBijective (fun x => (F (x,0)).1) ⟨hfi,hfs⟩ with
      map_rel_iff' := by
        intro x z
        change (F (x,0)).1 ≤ (F (z,0)).1 ↔ x ≤ z
        constructor
        · intro hx
          exact (F.le_iff_le.mp ⟨hx, by rw [h x,h z]⟩).1
        · intro hx
          exact (F.monotone (show (x,0) ≤ (z,0) from ⟨hx,le_rfl⟩)).1 }
  let g : ℝ ≃o ℝ :=
    { Equiv.ofBijective (fun y => (F (0,y)).2) ⟨hgi,hgs⟩ with
      map_rel_iff' := by
        intro y z
        change (F (0,y)).2 ≤ (F (0,z)).2 ↔ y ≤ z
        constructor
        · intro hy
          exact (F.le_iff_le.mp ⟨by rw [hfirst 0 y,hfirst 0 z],hy⟩).2
        · intro hy
          exact (F.monotone (show (0,y) ≤ (0,z) from ⟨le_rfl,hy⟩)).2 }
  exact ⟨f,g,he⟩

private def swapNullOrder : (ℝ × ℝ) ≃o (ℝ × ℝ) where
  toEquiv := Equiv.prodComm ℝ ℝ
  map_rel_iff' := by intro a b; exact and_comm

/-- Complete classification: an arbitrary product-order automorphism of the
real null plane is separated into increasing one-dimensional order isomorphisms,
possibly followed by one global exchange of the two null families. No smoothness,
separation, or null-family-preservation conclusion is assumed. -/
theorem null_plane_orderIso_classification (F : (ℝ × ℝ) ≃o (ℝ × ℝ)) :
    (∃ f g : ℝ ≃o ℝ, ∀ x y, F (x,y) = (f x,g y)) ∨
    (∃ f g : ℝ ≃o ℝ, ∀ x y, F (x,y) = (g y,f x)) := by
  rcases orderIso_horizontal_null_line F 0 with hv | hh
  · have h : ∀ x, ((F.trans swapNullOrder) (x,0)).2 =
        ((F.trans swapNullOrder) (0,0)).2 := hv
    obtain ⟨f,g,hfg⟩ := horizontal_separation (F.trans swapNullOrder) h
    right
    refine ⟨f,g,?_⟩
    intro x y
    have he := hfg x y
    have hx := congrArg Prod.snd he
    have hy := congrArg Prod.fst he
    exact Prod.ext hx hy
  · exact Or.inl (horizontal_separation F hh)

private theorem separated_full_rectangle_rigidity (F : (ℝ × ℝ) ≃o (ℝ × ℝ))
    (hvol : ∀ a b : ℝ × ℝ, a ≤ b →
      ((F b).1-(F a).1)*((F b).2-(F a).2) = (b.1-a.1)*(b.2-a.2))
    (f g : ℝ ≃o ℝ) (hfg : ∀ u v, F (u,v) = (f u,g v)) :
    ∃ a : ℝ, 0 < a ∧ ∀ u v,
      F (u,v) = (f 0+a*u,g 0+v/a) := by
  have hsigned (u v : ℝ) : (f u-f 0)*(g v-g 0) = u*v := by
    by_cases hu : 0 ≤ u
    · by_cases hv : 0 ≤ v
      · have h := hvol (0,0) (u,v) ⟨hu,hv⟩
        simpa only [hfg, Prod.fst, Prod.snd, sub_zero] using h
      · have h := hvol (0,v) (u,0) ⟨hu,le_of_not_ge hv⟩
        simp only [hfg, Prod.fst, Prod.snd, sub_zero, zero_sub] at h
        nlinarith
    · by_cases hv : 0 ≤ v
      · have h := hvol (u,0) (0,v) ⟨le_of_not_ge hu,hv⟩
        simp only [hfg, Prod.fst, Prod.snd, sub_zero, zero_sub] at h
        nlinarith
      · have h := hvol (u,v) (0,0) ⟨le_of_not_ge hu,le_of_not_ge hv⟩
        simp only [hfg, Prod.fst, Prod.snd, zero_sub] at h
        nlinarith
  obtain ⟨a,ha,hf,hg⟩ := separable_volume_rigidity f g
    (sub_pos.mpr (f.strictMono zero_lt_one)) hsigned
  refine ⟨a,ha,?_⟩
  intro u v
  rw [hfg, hf u, hg v]

/-- Full order-and-volume rigidity. Causal order alone supplies the null-family
classification; preservation of every causal rectangle's actual coordinate
area supplies reciprocal affine scales. A single global null-family exchange
is the only second branch. Differentiability is not required. -/
theorem causal_rectangle_volume_rigidity (F : (ℝ × ℝ) ≃o (ℝ × ℝ))
    (hvol : ∀ a b : ℝ × ℝ, a ≤ b →
      ((F b).1-(F a).1)*((F b).2-(F a).2) = (b.1-a.1)*(b.2-a.2)) :
    ∃ a b c : ℝ, 0 < a ∧
      ((∀ u v, F (u,v) = (b+a*u,c+v/a)) ∨
       (∀ u v, F (u,v) = (b+v/a,c+a*u))) := by
  rcases null_plane_orderIso_classification F with ⟨f,g,hfg⟩ | ⟨f,g,hfg⟩
  · obtain ⟨a,ha,h⟩ := separated_full_rectangle_rigidity F hvol f g hfg
    exact ⟨a,f 0,g 0,ha,Or.inl h⟩
  · let S := F.trans swapNullOrder
    have hs : ∀ u v, S (u,v) = (f u,g v) := by
      intro u v
      change (F (u,v)).swap = (f u,g v)
      rw [hfg]
      rfl
    have hsv : ∀ a b : ℝ × ℝ, a ≤ b →
        ((S b).1-(S a).1)*((S b).2-(S a).2) = (b.1-a.1)*(b.2-a.2) := by
      intro a b hab
      change ((F b).2-(F a).2)*((F b).1-(F a).1) = _
      rw [mul_comm]
      exact hvol a b hab
    obtain ⟨a,ha,h⟩ := separated_full_rectangle_rigidity S hsv f g hs
    refine ⟨a,g 0,f 0,ha,Or.inr ?_⟩
    intro u v
    exact Prod.ext (congrArg Prod.snd (h u v)) (congrArg Prod.fst (h u v))

/-- The full Lorentz-affine classification from an actual causal order
isomorphism preserving product Lebesgue measure. The rectangle-area equation
used internally is derived from `MeasurePreserving`, not separately assumed. -/
theorem measure_preserving_null_plane_lorentz
    (F : (ℝ × ℝ) ≃o (ℝ × ℝ))
    (hμ : MeasureTheory.MeasurePreserving F MeasureTheory.volume MeasureTheory.volume) :
    ∃ a b c : ℝ, 0 < a ∧
      ((∀ u v, F (u,v) = (b+a*u,c+v/a)) ∨
       (∀ u v, F (u,v) = (b+v/a,c+a*u))) := by
  apply causal_rectangle_volume_rigidity F
  intro a b hab
  have hm := hμ.measure_preimage
    (show MeasurableSet (Icc (F a) (F b)) from measurableSet_Icc).nullMeasurableSet
  rw [F.preimage_Icc, F.symm_apply_apply, F.symm_apply_apply] at hm
  have hrect (a b : ℝ × ℝ) (hab : a ≤ b) :
      MeasureTheory.volume (Icc a b) =
        ENNReal.ofReal ((b.1-a.1)*(b.2-a.2)) := by
    rw [Icc_prod_eq, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab.1)]
  rw [hrect a b hab, hrect (F a) (F b) (F.monotone hab)] at hm
  apply (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (sub_nonneg.mpr (F.monotone hab).1) (sub_nonneg.mpr (F.monotone hab).2))
    (mul_nonneg (sub_nonneg.mpr hab.1) (sub_nonneg.mpr hab.2))).mp
  exact hm.symm

end TongWorld
