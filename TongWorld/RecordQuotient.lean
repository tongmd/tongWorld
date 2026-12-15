import TongWorld.LocalLatticeClock
import TongWorld.RecordMerge
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Action.TypeTags

/-!
# Labelled commuting button systems and their kernel law

For a fixed origin, a reachable commuting tuple of permutations determines
a unique lattice quotient with labels. The fibre over any lattice of index
equal to the state count has exactly (n-1)! tuples, giving the conditional
uniform law without assuming a free action of state permutations.
-/

namespace TongWorld.RecordQuotient

open TongWorld.LocalLatticeClock
open scoped Classical
noncomputable section

variable {d : ℕ} {X : Type*}

abbrev Buttons (d : ℕ) (X : Type*) := Fin d → Equiv.Perm X

abbrev generated (σ : Buttons d X) := Subgroup.closure (Set.range σ)

/-- Every state is reached by a finite product of buttons and inverses. -/
def Reachable (o : X) (σ : Buttons d X) : Prop :=
  ∀ x : X, ∃ g : generated σ, g.val o = x

def Good (o : X) (σ : Buttons d X) : Prop :=
  Reachable o σ ∧ ∀ i j, σ i * σ j = σ j * σ i

abbrev Kernel (d : ℕ) := AddSubgroup (Lattice d)

abbrev Labelling (K : Kernel d) (o : X) :=
  {e : (Lattice d ⧸ K) ≃ X // e 0 = o}

variable (K : Kernel d) (o : X)

def projection : Lattice d →+ (Lattice d ⧸ K) := QuotientAddGroup.mk' K

theorem projection_surjective : Function.Surjective (projection K) :=
  QuotientAddGroup.mk'_surjective K

/-- Transport the standard quotient translations along a pointed labelling. -/
def buttons (e : Labelling K o) : Buttons d X := fun i =>
  (e.val.symm.trans (Equiv.addRight (projection K (unitStep i)))).trans e.val

theorem buttons_apply (e : Labelling K o) (i : Fin d) (y : Lattice d ⧸ K) :
    buttons K o e i (e.val y) = e.val (y + projection K (unitStep i)) := by
  simp [buttons]

def Realizes (σ : Buttons d X) : Prop := ∃ e : Labelling K o, buttons K o e = σ

/-- The homomorphism determined by the d marked generators. -/
def markedHom {A : Type*} [AddCommGroup A] (a : Fin d → A) : Lattice d →+ A where
  toFun m := ∑ i, m i • a i
  map_zero' := by simp
  map_add' m n := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

theorem markedHom_unit {A : Type*} [AddCommGroup A] (a : Fin d → A) (i : Fin d) :
    markedHom a (unitStep i) = a i := by
  change ∑ j, (if j = i then (1:ℤ) else 0) • a j = a i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp


theorem projection_kernel : (projection K).ker = K := QuotientAddGroup.ker_mk' K

theorem realizes_index {σ : Buttons d X} (h : Realizes K o σ) : K.index = Nat.card X := by
  obtain ⟨e,_⟩ := h
  rw [AddSubgroup.index_eq_card]
  exact Nat.card_congr e.val

/-- The generated abelian group acts regularly. In additive notation the
coordinate map is the sum of the marked generators with integer coefficients. -/
theorem good_has_kernel {σ : Buttons d X} (h : Good o σ) : ∃ K, Realizes K o σ := by
  have hcomm : ∀ x ∈ Set.range σ, ∀ y ∈ Set.range σ, x * y = y * x := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact h.2 i j
  letI : CommGroup (generated σ) := Subgroup.closureCommGroupOfComm hcomm
  let a : Fin d → Additive (generated σ) := fun i =>
    Additive.ofMul ⟨σ i, Subgroup.subset_closure ⟨i,rfl⟩⟩
  let φ := markedHom a
  have hs : Function.Surjective φ := by
    intro u
    change ∃ m, φ m = Additive.ofMul u.toMul
    obtain ⟨g,hg⟩ := u.toMul
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      exact ⟨unitStep i, markedHom_unit a i⟩
    | one => exact ⟨0, map_zero φ⟩
    | mul g j hg hj ig ij =>
      obtain ⟨m,hm⟩ := ig
      obtain ⟨n,hn⟩ := ij
      exact ⟨m+n,by rw [map_add,hm,hn]; rfl⟩
    | inv g hg ig =>
      obtain ⟨m,hm⟩ := ig
      exact ⟨-m,by rw [map_neg,hm]; rfl⟩
  have bij : Function.Bijective (fun g : generated σ => g.val o) := by
    refine ⟨?_,h.1⟩
    intro g j he
    change g.val o = j.val o at he
    apply Subtype.ext
    ext x
    obtain ⟨u,rfl⟩ := h.1 x
    change (g*u).val o = (j*u).val o
    rw [mul_comm g, mul_comm j]
    change u.val (g.val o) = u.val (j.val o)
    rw [he]
  let q := QuotientAddGroup.quotientKerEquivOfSurjective φ hs
  let E : Additive (generated σ) ≃ X := Equiv.ofBijective (fun g => g.toMul.val o) bij
  let e : Labelling φ.ker o := ⟨q.toEquiv.trans E, by
    change E (q 0) = o
    rw [map_zero]
    rfl⟩
  refine ⟨φ.ker,e,?_⟩
  funext i
  ext x
  obtain ⟨y,rfl⟩ := e.val.surjective x
  rw [buttons_apply]
  change E (q (y + projection φ.ker (unitStep i))) = (σ i) (E (q y))
  have hq : q (projection φ.ker (unitStep i)) = a i := markedHom_unit a i
  rw [map_add, hq, add_comm]
  rfl

/-- A labelled quotient is reachable, and reversing any two letters is harmless. -/
theorem buttons_good (e : Labelling K o) : Good o (buttons K o e) := by
  let σ := buttons K o e
  constructor
  · have path (w : List (Fin d × Bool)) :
        ∃ g : generated σ, g.val o = e.val (projection K (net w)) := by
      induction w with
      | nil => exact ⟨1,by rw [net, map_zero, e.property]; rfl⟩
      | cons a w ih =>
        obtain ⟨g,hg⟩ := ih
        obtain ⟨i,b⟩ := a
        let p : generated σ := ⟨σ i, Subgroup.subset_closure ⟨i, rfl⟩⟩
        rw [net,map_add]
        cases b
        · refine ⟨p⁻¹ * g, ?_⟩
          apply (buttons K o e i).injective
          change σ i ((σ i)⁻¹ (g.val o)) = buttons K o e i _
          rw [Equiv.Perm.apply_inv_self, hg, buttons_apply]
          simp [step]
        · refine ⟨p*g, ?_⟩
          change buttons K o e i (g.val o) = _
          rw [hg,buttons_apply]
          rfl
    intro x
    obtain ⟨y,rfl⟩ := e.val.surjective x
    obtain ⟨m,rfl⟩ := projection_surjective K y
    obtain ⟨w,rfl,_⟩ := shortest_word m
    exact path w
  · intro i j
    ext x
    obtain ⟨y,rfl⟩ := e.val.surjective x
    simp only [Equiv.Perm.mul_apply, buttons_apply]
    rw [add_right_comm]

/-- One labelled tuple fixes the entire evaluation map out of the lattice. -/
theorem chart_intertwines {L : Kernel d} (e : Labelling K o) (f : Labelling L o)
    (ρ : Equiv.Perm X) (ho : ρ o = o)
    (h : ∀ i x, ρ (buttons K o e i x) = buttons L o f i (ρ x)) (m : Lattice d) :
    ρ (e.val (projection K m)) = f.val (projection L m) := by
  obtain ⟨w,rfl,hw⟩ := shortest_word m
  clear hw
  induction w with
  | nil => rw [net,map_zero (projection K),map_zero (projection L),e.property,f.property,ho]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    rw [net,map_add (projection K),map_add (projection L)]
    cases b
    · apply (buttons L o f i).injective
      rw [← h, buttons_apply, buttons_apply]
      simp only [step, Bool.false_eq_true, if_false, map_neg (projection K), map_neg (projection L), neg_add_cancel_right]
      exact ih
    · change ρ (e.val (projection K (net w) + projection K (unitStep i))) =
        f.val (projection L (net w) + projection L (unitStep i))
      rw [← buttons_apply, ← buttons_apply, h, ih]

theorem chart_eq {L : Kernel d} (e : Labelling K o) (f : Labelling L o)
    (he : buttons K o e = buttons L o f) (m : Lattice d) :
    e.val (projection K m) = f.val (projection L m) :=
  chart_intertwines K o e f (Equiv.refl _) rfl (fun _ _ => by rw [he]; rfl) m

theorem realizes_unique {L : Kernel d} {σ : Buttons d X}
    (hK : Realizes K o σ) (hL : Realizes L o σ) : K = L := by
  obtain ⟨e, rfl⟩ := hK
  obtain ⟨f,hf⟩ := hL
  ext m
  have he := chart_eq K o e f hf.symm m
  have hk : m ∈ K ↔ e.val (projection K m) = o := by
    exact (QuotientAddGroup.eq_zero_iff m).symm.trans (e.val.injective.eq_iff' e.property).symm
  have hl : m ∈ L ↔ f.val (projection L m) = o := by
    exact (QuotientAddGroup.eq_zero_iff m).symm.trans (f.val.injective.eq_iff' f.property).symm
  rw [hk,hl,he]


theorem buttons_injective : Function.Injective (buttons K o) := by
  intro e f he
  apply Subtype.ext
  ext x
  obtain ⟨m,rfl⟩ := projection_surjective K x
  exact chart_eq K o e f he m

/-- Every reachable commuting tuple has a unique lattice kernel and is
a relabelling of its marked quotient. -/
theorem good_iff_unique_kernel (σ : Buttons d X) :
    Good o σ ↔ ∃! K, Realizes K o σ := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := good_has_kernel o h
    exact ⟨K,hK,fun L hL => realizes_unique L o hL hK⟩
  · rintro ⟨K,⟨e,rfl⟩,_⟩
    exact buttons_good K o e

/-- The two labelled actions with a common kernel are intertwined by
exactly one state permutation fixing the origin. -/
theorem unique_relabelling {σ τ : Buttons d X} (hσ : Realizes K o σ) (hτ : Realizes K o τ) :
    ∃! ρ : Equiv.Perm X, ρ o = o ∧ ∀ i x, ρ (σ i x) = τ i (ρ x) := by
  obtain ⟨e,rfl⟩ := hσ
  obtain ⟨f,rfl⟩ := hτ
  let ρ := e.val.symm.trans f.val
  have hρ (y : Lattice d ⧸ K) : ρ (e.val y) = f.val y := by simp [ρ]
  refine ⟨ρ, ⟨?_,?_⟩,?_⟩
  · exact (congrArg ρ e.property.symm).trans ((hρ 0).trans f.property)
  · intro i x
    obtain ⟨y,rfl⟩ := e.val.surjective x
    rw [buttons_apply, hρ, hρ, buttons_apply]
  · rintro π ⟨ho, hp⟩
    ext x
    obtain ⟨y,rfl⟩ := e.val.surjective x
    obtain ⟨m,rfl⟩ := projection_surjective K y
    exact (chart_intertwines K o e f π ho hp m).trans (hρ _).symm

/-- The quotient map has precisely the prescribed kernel. -/
theorem quotient_coordinates {σ : Buttons d X} (h : Good o σ) :
    ∃ (K : Kernel d) (e : (Lattice d ⧸ K) ≃ X),
      e 0 = o ∧ K.index = Nat.card X ∧ Function.Surjective (projection K) ∧
      (projection K).ker = K ∧
      ∀ i m, σ i (e (projection K m)) = e (projection K (m + unitStep i)) := by
  obtain ⟨K, e, rfl⟩ := good_has_kernel o h
  refine ⟨K,e.val,e.property,realizes_index K o ⟨e,rfl⟩,projection_surjective K,
    projection_kernel K, ?_⟩
  intro i m
  rw [buttons_apply,map_add (projection K)]

private def freeOrigin :
    ((Lattice d ⧸ K) ≃ X) ≃ X × Labelling K o where
  toFun f := (f 0, ⟨f.trans (Equiv.swap (f 0) o), by simp⟩)
  invFun p := p.2.val.trans (Equiv.swap p.1 o)
  left_inv f := by
    ext x
    simp
  right_inv p := by
    rcases p with ⟨y,e⟩
    have he := e.property
    apply Prod.ext
    · simp [he]
    · apply Subtype.ext
      ext x
      simp [he]

abbrev IndexKernel (d : ℕ) (X : Type*) := {K : Kernel d // K.index = Nat.card X}

abbrev Worlds (d : ℕ) (o : X) := {σ : Buttons d X // Good o σ}

/-- Kernel of the actual permutation tuple, independent of any chart choices. -/
def kernelOf (w : Worlds d o) : IndexKernel d X :=
  ⟨(good_has_kernel o w.property).choose,
    realizes_index _ o (good_has_kernel o w.property).choose_spec⟩

theorem kernelOf_spec (w : Worlds d o) : Realizes (kernelOf o w).val o w.val :=
  (good_has_kernel o w.property).choose_spec

theorem kernelOf_eq (w : Worlds d o) (L : IndexKernel d X) :
    kernelOf o w = L ↔ Realizes L.val o w.val := by
  constructor
  · rintro rfl
    exact kernelOf_spec o w
  · intro hL
    exact Subtype.ext (realizes_unique _ o (kernelOf_spec o w) hL)

variable [Finite X]

private theorem label_exists (hK : K.index = Nat.card X) : Nonempty (Labelling K o) := by
  letI : Nonempty X := ⟨o⟩
  rw [AddSubgroup.index_eq_card] at hK
  letI := Nat.finite_of_card_ne_zero (α := Lattice d ⧸ K) (by rw [hK]; exact Nat.card_pos.ne')
  letI := Fintype.ofFinite (Lattice d ⧸ K)
  letI := Fintype.ofFinite X
  let f : (Lattice d ⧸ K) ≃ X :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,hK])
  exact ⟨(freeOrigin K o f).2⟩

theorem labels_card (hK : K.index = Nat.card X) :
    Nat.card (Labelling K o) = (Nat.card X - 1).factorial := by
  letI : Nonempty X := ⟨o⟩
  obtain ⟨e⟩ := label_exists K o hK
  letI := Fintype.ofFinite X
  letI := Fintype.ofEquiv X e.val.symm
  have h := Nat.card_congr (freeOrigin K o)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := (Lattice d ⧸ K) ≃ X),
    Fintype.card_equiv e.val, Fintype.card_congr e.val, ← Nat.card_eq_fintype_card] at h
  apply Nat.mul_left_cancel (Nat.card_pos (α := X))
  rw [Nat.mul_factorial_pred Nat.card_pos.ne',h]

theorem kernel_surjective : Function.Surjective (kernelOf (d := d) o) := by
  intro L
  obtain ⟨e⟩ := label_exists L.val o L.property
  exact ⟨⟨buttons L.val o e,buttons_good L.val o e⟩,(kernelOf_eq o _ L).mpr ⟨e,rfl⟩⟩

theorem kernel_fiber_card (L : IndexKernel d X) :
    Nat.card {w : Worlds d o // kernelOf o w = L} = (Nat.card X - 1).factorial := by
  let f : Labelling L.val o → {w : Worlds d o // kernelOf o w = L} := fun e =>
    ⟨⟨buttons L.val o e, buttons_good L.val o e⟩,(kernelOf_eq o _ L).mpr ⟨e,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e g he
      exact buttons_injective L.val o (congrArg (fun x => x.val.val) he)
    · rintro ⟨w,hw⟩
      obtain ⟨e,he⟩ := (kernelOf_eq o w L).mp hw
      exact ⟨e,Subtype.ext (Subtype.ext he)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), labels_card _ _ L.property]


/-- Decompose a kernel event into its disjoint fibres of labelled worlds. -/
private def eventFibres (P : IndexKernel d X → Prop) :
    (Σ L : {L // P L}, {w : Worlds d o // kernelOf o w = L.val}) ≃
      {w : Worlds d o // P (kernelOf o w)} where
  toFun a := ⟨a.2.val, a.2.property.symm ▸ a.1.property⟩
  invFun w := ⟨⟨kernelOf o w.val,w.property⟩,⟨w.val,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨L,hL⟩,⟨w,hw⟩⟩
    change kernelOf o w = L at hw
    subst L
    rfl
  right_inv _ := rfl

private theorem finite_worlds : Finite (Worlds d o) := by
  letI := Fintype.ofFinite X
  unfold Worlds Buttons
  infer_instance

include o in
theorem kernels_finite : Finite (IndexKernel d X) := by
  letI := finite_worlds (d := d) o
  exact Finite.of_surjective _ (kernel_surjective (d := d) o)

theorem kernel_event_count (P : IndexKernel d X → Prop) :
    Nat.card {w : Worlds d o // P (kernelOf o w)} =
      Nat.card {L // P L} * (Nat.card X - 1).factorial := by
  letI := finite_worlds (d := d) o
  letI := kernels_finite (d := d) o
  letI := Fintype.ofFinite {L // P L}
  rw [← Nat.card_congr (eventFibres o P), Nat.card_sigma]
  simp only [kernel_fiber_card, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card (α := {L // P L})]

theorem world_count : Nat.card (Worlds d o) =
    Nat.card (IndexKernel d X) * (Nat.card X - 1).factorial := by
  letI := finite_worlds (d := d) o
  letI := kernels_finite (d := d) o
  letI := Fintype.ofFinite (IndexKernel d X)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (kernelOf (d := d) o)), Nat.card_sigma]
  simp only [kernel_fiber_card, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card (α := IndexKernel d X)]

/-- The uniform law on labelled permutation tuples, conditional on reachability
and commutation, pushes forward to the uniform law on index-n subgroups. -/
theorem uniform_kernel_law (P : IndexKernel d X → Prop) :
    (Nat.card {w : Worlds d o // P (kernelOf o w)} : ℚ) / Nat.card (Worlds d o) =
      (Nat.card {L // P L} : ℚ) / Nat.card (IndexKernel d X) := by
  rw [kernel_event_count, world_count, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by exact_mod_cast Nat.factorial_ne_zero _)


/-- Projection onto one coordinate modulo n supplies a witness for every d>0. -/
theorem world_count_pos (hd : 0 < d) : 0 < Nat.card (Worlds d o) := by
  letI : Nonempty X := ⟨o⟩
  letI : NeZero (Nat.card X) := ⟨Nat.card_pos.ne'⟩
  let i : Fin d := ⟨0,hd⟩
  let φ : Lattice d →+ ZMod (Nat.card X) :=
    (Int.castAddHom _).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i)
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective y
    exact ⟨fun _ => a,ha⟩
  have hi : φ.ker.index = Nat.card X := by
    rw [AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hs).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨w,_⟩ := kernel_surjective o (⟨φ.ker,hi⟩ : IndexKernel d X)
  exact Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨⟨w⟩,finite_worlds o⟩)

/-- Crude lower bound for the conditional probability of commutation, under
independent uniform button permutations conditioned on reachability. -/
theorem reachable_prior_lower (hd : 0 < d) :
    1 / ((Nat.card X).factorial : ℚ)^d ≤
      (Nat.card (Worlds d o) : ℚ) / Nat.card {σ : Buttons d X // Reachable o σ} := by
  letI := Fintype.ofFinite X
  let R := {σ : Buttons d X // Reachable o σ}
  have hu : Nat.card R ≤ (Nat.card X).factorial ^ d := by
    have he : Nat.card (Buttons d X) = (Nat.card X).factorial ^ d := by
      rw [Buttons, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_perm,
        Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card]
    rw [← he]
    exact Nat.card_le_card_of_injective (fun x : R => x.val) Subtype.val_injective
  have hg := world_count_pos o hd
  have hl : Nat.card (Worlds d o) ≤ Nat.card R :=
    Nat.card_le_card_of_injective (fun w : Worlds d o => (⟨w.val,w.property.1⟩ : R))
      (fun _ _ he => Subtype.ext (congrArg (fun r : R => r.val) he))
  have hr : 0 < (Nat.card R : ℚ) := by exact_mod_cast hg.trans_le hl
  have hf : 0 < ((Nat.card X).factorial : ℚ) ^ d := by positivity
  apply (div_le_div_iff₀ hf hr).mpr
  rw [one_mul]
  exact (show (Nat.card R : ℚ) ≤ ((Nat.card X).factorial : ℚ)^d by exact_mod_cast hu).trans
    (le_mul_of_one_le_left hf.le (by exact_mod_cast (show 1 ≤ Nat.card (Worlds d o) from hg)))

end
end TongWorld.RecordQuotient
