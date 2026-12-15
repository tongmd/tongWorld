import TongWorld.LazyOrbit
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Simultaneous evaluation of a random button word

Run the walk on the orbit of the ordered pair (o,v). Its uniform law
is the image of the uniform group element. Extending a law by zero
off the orbit preserves both its mass and its total variation distance.
-/

namespace TongWorld.RecordTest
open MulAction RecordMerge
open scoped Classical
noncomputable section

variable {G I X : Type*} [Group G] [MulAction G X]

/-- In a finite orbit, a forward closed set is also inverse closed. -/
theorem connected_of_generators [Finite X] (σ : I → G)
    (hσ : Subgroup.closure (Set.range σ) = ⊤)
    (ht : ∀ x y : X, ∃ g : G, g • x = y) :
    LazyOrbit.Connected (fun i => MulAction.toPerm (σ i) : I → Equiv.Perm X) := by
  intro s hs hclose y
  obtain ⟨x,hx⟩ := hs
  obtain ⟨g,rfl⟩ := ht x y
  have hg : g ∈ Subgroup.closure (Set.range σ) := by rw [hσ]; trivial
  suffices h : ∀ z ∈ s, g • z ∈ s from h x hx
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact hclose i
  | one => simp
  | mul a b _ _ ha hb =>
    intro z hz
    rw [mul_smul]
    exact ha _ (hb _ hz)
  | inv a _ ha =>
    intro z hz
    let f : s → s := fun v => ⟨a • v.val, ha v.val v.property⟩
    have hf : Function.Injective f := fun _ _ h =>
      Subtype.ext ((MulAction.injective a) (congrArg Subtype.val h))
    obtain ⟨w,hw⟩ := Finite.surjective_of_injective hf ⟨z,hz⟩
    have he : a • w.val = z := congrArg Subtype.val hw
    rw [← he, inv_smul_smul]
    exact w.property

abbrev PairOrbit (G : Type*) [Group G] [MulAction G X] (o v : X) :=
  ↥(orbit G (o,v))

def originPair (G : Type*) [Group G] [MulAction G X] (o v : X) : PairOrbit G o v :=
  ⟨(o,v), mem_orbit_self _⟩

def pairButtons (σ : I → G) (o v : X) : I → Equiv.Perm (PairOrbit G o v) :=
  fun i => MulAction.toPerm (σ i)

theorem pair_reach (G : Type*) [Group G] [MulAction G X] (o v : X) :
    Function.Surjective (fun g : G => g • originPair G o v) := by
  intro z
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp z.property
  exact ⟨g, Subtype.ext hg⟩

theorem pair_connected [Finite X] (σ : I → G) (hσ : Subgroup.closure (Set.range σ) = ⊤)
    (o v : X) : LazyOrbit.Connected (pairButtons σ o v) := by
  apply connected_of_generators σ hσ
  intro x y
  obtain ⟨g,rfl⟩ := pair_reach G o v x
  obtain ⟨h,rfl⟩ := pair_reach G o v y
  exact ⟨h*g⁻¹, by simp [mul_smul]⟩

variable {o v : X}

def extendPair (q : PairOrbit G o v → ℚ) (u y : X) : ℚ :=
  if h : (u,y) ∈ orbit G (o,v) then q ⟨(u,y),h⟩ else 0

theorem extendPair_supported (o : X) (q : ∀ v, PairOrbit G o v → ℚ) :
    Supported G o (fun v => extendPair (q v)) := by
  intro v u y h
  by_cases hw : (u,y) ∈ orbit G (o,v)
  · obtain ⟨g,hg⟩ := mem_orbit_iff.mp hw
    exact ⟨g,congrArg Prod.fst hg,congrArg Prod.snd hg⟩
  · exact (h (dif_neg hw)).elim

variable [Fintype X]

theorem pair_card_le (G : Type*) [Group G] [MulAction G X] (o v : X) :
    Fintype.card (PairOrbit G o v) ≤ (Fintype.card X)^2 := by
  simpa only [Fintype.card_prod, sq] using
    (Fintype.card_subtype_le (fun z : X × X => z ∈ orbit G (o,v)))

theorem extendPair_sum (q : PairOrbit G o v → ℚ) :
    (∑ u, ∑ y, extendPair q u y) = ∑ z, q z := by
  rw [← Fintype.sum_prod_type (fun z : X × X => extendPair q z.1 z.2)]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro z hz
    exact dif_neg (fun h => hz ⟨⟨z,h⟩,rfl⟩)
  · intro z
    unfold extendPair
    rw [dif_pos z.property]

theorem extendPair_joint (o : X) (q : ∀ v, PairOrbit G o v → ℚ)
    (hq : ∀ v, IsLaw (q v)) : IsJoint (fun v => extendPair (q v)) := by
  constructor
  · intro v u y
    dsimp only [extendPair]
    split
    · exact (hq v).1 _
    · exact le_rfl
  · intro v
    exact (extendPair_sum (q v)).trans (hq v).2

theorem extendPair_dist (p q : PairOrbit G o v → ℚ) :
    (∑ u, ∑ y, |extendPair p u y - extendPair q u y|) = ∑ z, |p z - q z| := by
  rw [← extendPair_sum (fun z => |p z - q z|)]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : (u,y) ∈ orbit G (o,v) <;> simp [extendPair,h]

theorem ideal_on_orbit (G : Type*) [Group G] [Fintype G] [MulAction G X] (o v : X) :
    ideal G o v = extendPair (G := G) (o := o) (v := v)
      (fun _ => 1 / (Fintype.card (PairOrbit G o v) : ℚ)) := by
  funext u y
  let f (z : PairOrbit G o v) := hit (z.val.1 = u) * hit (z.val.2 = y)
  change mean (fun g : G => f (g • originPair G o v)) = _
  rw [endpoint_uniform _ (pair_reach G o v) f,mean]
  by_cases h : (u,y) ∈ orbit G (o,v)
  · let z : PairOrbit G o v := ⟨(u,y),h⟩
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _), extendPair, dif_pos h]
    · simp [z, f, hit]
    · intro x _ hx
      by_cases hu : x.val.1 = u
      · have hy : x.val.2 ≠ y := fun he => hx (Subtype.ext (Prod.ext hu he))
        simp [f,hit,hy]
      · simp [f,hit,hu]
  · rw [extendPair, dif_neg h, Finset.sum_eq_zero, zero_div]
    intro x _
    by_cases hu : x.val.1 = u
    · have hy : x.val.2 ≠ y := fun he =>
        h ((show x.val = (u,y) from Prod.ext hu he) ▸ x.property)
      simp [f,hit,hy]
    · simp [f,hit,hu]

variable [Fintype I]

/-- Run exactly L steps of the specified lazy simultaneous walk. -/
def pairWalk (σ : I → G) (o : X) (L : ℕ) : PairLaw X :=
  fun v => extendPair (LazyOrbit.walk (pairButtons σ o v) (originPair G o v) L)

theorem pairWalk_joint [Nonempty I] (σ : I → G) (o : X) (L : ℕ) :
    IsJoint (pairWalk σ o L) :=
  extendPair_joint o _ (fun _ => LazyOrbit.walk_law _ _ _)

omit [Fintype X] in
theorem pairWalk_supported (σ : I → G) (o : X) (L : ℕ) :
    Supported G o (pairWalk σ o L) :=
  extendPair_supported o _

theorem pairWalk_tv [Fintype G] (σ : I → G) (o v : X) (L : ℕ) :
    jointTV (ideal G o) (pairWalk σ o L) v =
    (∑ z, |1 / (Fintype.card (PairOrbit G o v) : ℚ) -
      LazyOrbit.walk (pairButtons σ o v) (originPair G o v) L z|) / 2 := by
  rw [jointTV,ideal_on_orbit]
  exact congrArg (· / 2) (extendPair_dist _ _)

end
end TongWorld.RecordTest
