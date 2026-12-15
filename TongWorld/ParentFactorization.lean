import TongWorld.UnifiedCriticalWindow
import Mathlib.Logic.Equiv.Fintype

/-!
# Multiplicativity of the ambient score across a one-way cut

The parent of a vertex may lie outside its own block. This can change
tree assignments. It cannot create a new active circuit across the cut.
-/

namespace TongWorld.TemporalSelection
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem cover_fixed_count {E : V → V → Prop} {p : V → V}
    (d : ParentCycleCover E p) :
    numFixedPoints E (0 : ZMod 2) (fun v => (p v, (1 : Multiplicative (ZMod 2)))) =
      2 ^ @Fintype.card d.Index d.finiteIndex := by
  letI := d.finiteIndex
  rw [numFixedPoints_eq_cycle_product E (0 : ZMod 2) (fun v => (p v, (1 : Multiplicative (ZMod 2)))) d.vertices d.cut d.wrap d.step]
  have help (i : d.Index) :
      cycleProd (groupCycleLabels (fun v => (p v, (1 : Multiplicative (ZMod 2)))) d.vertices i) = 1 := by
    simp [cycleProd, groupCycleLabels, List.ofFn_const]
  simp only [help, fixCount_one, ZMod.card, Finset.prod_const, Finset.card_univ]

theorem activeCycleCount_eq_cover {E : V → V → Prop} {p : V → V}
    (d : ParentCycleCover E p) :
    activeCycleCount E p = @Fintype.card d.Index d.finiteIndex := by
  apply Nat.pow_right_injective (by decide : 1 < 2)
  exact (cover_fixed_count (parentCycleCover E p)).symm.trans (cover_fixed_count d)

private def blockRel {A B : Type} (R : A → A → Prop) (T : B → B → Prop) :
    A ⊕ B → A ⊕ B → Prop
  | .inl i, .inl j => R i j
  | .inr i, .inr j => T i j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False

private theorem block_dag {A B : Type} {R : A → A → Prop} {T : B → B → Prop}
    (hr : DAG R) (ht : DAG T) : DAG (blockRel R T) := by
  have paths {i j : A ⊕ B} (h : Relation.TransGen (blockRel R T) i j) :
      blockRel (Relation.TransGen R) (Relation.TransGen T) i j := by
    induction h with
    | @single j h =>
      cases i <;> cases j <;> simp only [blockRel] at * <;> first | exact h | exact .single h
    | @tail j k _ h ih =>
      cases i <;> cases j <;> cases k <;> simp only [blockRel] at * <;>
        first | contradiction | trivial | exact ih.tail h
  rintro (i|i) h
  · exact hr i (paths h)
  · exact ht i (paths h)

variable {s r k n : ℕ}

/-- Any orientation of the cross edges in one direction admits this
decomposition. The two internal relations need not be tournaments. -/
theorem active_count_join (e : Fin s ⊕ Fin r ≃ Fin k)
    {E : Fin k → Fin k → Prop} {A : Fin s → Fin s → Prop} {B : Fin r → Fin r → Prop}
    {p : Fin k → Fin k} {l : Fin s → Fin s} {d : Fin r → Fin r}
    (hl : ∀ i j, (E (e (.inl i)) (e (.inl j)) ∧ p (e (.inl j)) = e (.inl i)) ↔
      (A i j ∧ l j = i))
    (hr : ∀ i j, (E (e (.inr i)) (e (.inr j)) ∧ p (e (.inr j)) = e (.inr i)) ↔
      (B i j ∧ d j = i))
    (hc : ∀ i j, ¬ E (e (.inr i)) (e (.inl j))) :
    activeCycleCount E p = activeCycleCount A l + activeCycleCount B d := by
  let a := parentCycleCover A l
  let b := parentCycleCover B d
  letI := a.finiteIndex
  letI := b.finiteIndex
  let L : a.Index ⊕ b.Index → ℕ := Sum.elim a.length b.length
  let f : (Σ i, Fin (L i + 1)) ↪ Fin k :=
    (Equiv.sumSigmaDistrib (fun i => Fin (L i + 1))).toEmbedding.trans
      ((a.vertices.sumMap b.vertices).trans e.toEmbedding)
  have hw : ∀ i, E (f ⟨i, Fin.last (L i)⟩) (f ⟨i, 0⟩) ∧
      p (f ⟨i, 0⟩) = f ⟨i, Fin.last (L i)⟩ := by
    rintro (i|i)
    · exact (hl _ _).mpr (a.wrap i)
    · exact (hr _ _).mpr (b.wrap i)
  have hs : ∀ i (j : Fin (L i)), E (f ⟨i, j.castSucc⟩) (f ⟨i, j.succ⟩) ∧
      p (f ⟨i, j.succ⟩) = f ⟨i, j.castSucc⟩ := by
    rintro (i|i) j
    · exact (hl _ _).mpr (a.step i j)
    · exact (hr _ _).mpr (b.step i j)
  have hcut : IsFeedbackVertexSet (fun u v => E u v ∧ p v = u) (Finset.univ.map f) := by
    intro v hv
    apply block_dag a.cut b.cut (e.symm v)
    refine Relation.TransGen.lift e.symm ?_ hv
    intro u w
    obtain ⟨i, rfl⟩ := e.surjective u
    obtain ⟨j, rfl⟩ := e.surjective w
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rintro ⟨hed, hout⟩
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        refine ⟨(hl _ _).mp hed, ?_⟩
        intro hj
        obtain ⟨⟨z,t⟩, _, rfl⟩ := Finset.mem_map.mp hj
        exact hout (Finset.mem_map.mpr ⟨⟨.inl z,t⟩, Finset.mem_univ _, rfl⟩)
      | inr j => exact True.intro
    | inr i =>
      cases j with
      | inl j => exact (hc i j hed.1).elim
      | inr j =>
        refine ⟨(hr _ _).mp hed, ?_⟩
        intro hj
        obtain ⟨⟨z,t⟩, _, rfl⟩ := Finset.mem_map.mp hj
        exact hout (Finset.mem_map.mpr ⟨⟨.inr z,t⟩, Finset.mem_univ _, rfl⟩)
  let cover : ParentCycleCover E p := ⟨_, inferInstance, L, f, hw, hs, hcut⟩
  rw [activeCycleCount_eq_cover cover, activeCycleCount_eq_cover a, activeCycleCount_eq_cover b]
  exact Fintype.card_sum


/-- A local parent alphabet can be recoded inside the ambient alphabet by
a permutation. The images of the inactive symbols are immaterial. -/
private theorem recode {b : ℕ} (hkn : k ≤ n) (hbn : b ≤ n) (i : Fin b ↪ Fin k) :
    ∃ τ : Equiv.Perm (Fin n), ∀ j, τ (Fin.castLE hkn (i j)) = Fin.castLE hbn j := by
  let u : Fin b ↪ Fin n := i.trans (Fin.castLEEmb hkn)
  let v := Fin.castLEEmb hbn
  let d := u.toEquivRange.symm.trans v.toEquivRange
  refine ⟨d.extendSubtype, fun j => ?_⟩
  change d.extendSubtype (u j) = v j
  rw [d.extendSubtype_apply_of_mem (u j) (Set.mem_range_self j)]
  simp [d]

private theorem active_recode {b : ℕ} (hkn : k ≤ n) (hbn : b ≤ n) (i : Fin b ↪ Fin k)
    (τ : Equiv.Perm (Fin n)) (ht : ∀ j, τ (Fin.castLE hkn (i j)) = Fin.castLE hbn j)
    {E : Fin k → Fin k → Prop} {A : Fin b → Fin b → Prop}
    (hA : IsTournament A) (he : ∀ u v, E (i u) (i v) ↔ A u v)
    (p : Fin k → Fin n) (u v : Fin b) :
    (E (i u) (i v) ∧ ambientParent p (i v) = i u) ↔
      (A u v ∧ ambientParent (fun j => τ (p (i j))) v = u) := by
  rw [he]
  by_cases h : u = v
  · subst v; simp [hA.1]
  rw [ambientParent_pin hkn p (i.injective.ne h), ambientParent_pin hbn _ h,
    ← ht, τ.injective.eq_iff]

/-- Exact multiplicativity across a one-way cut, for every real penalty.
The choice space in both factors is the same ambient set of n parents. -/
theorem ambient_score_factor {E : Fin k → Fin k → Prop} {A : Fin s → Fin s → Prop}
    {B : Fin r → Fin r → Prop} (e : Fin s ⊕ Fin r ≃ Fin k) (hkn : k ≤ n)
    (hA : IsTournament A) (hB : IsTournament B)
    (hl : ∀ i j, E (e (.inl i)) (e (.inl j)) ↔ A i j)
    (hr : ∀ i j, E (e (.inr i)) (e (.inr j)) ↔ B i j)
    (hc : ∀ i j, ¬ E (e (.inr i)) (e (.inl j))) (κ : ℝ) :
    ambientAlphaScore n κ E = ambientAlphaScore n κ A * ambientAlphaScore n κ B := by
  have hsr : s + r = k := by simpa using Fintype.card_congr e
  have hs : s ≤ n := by omega
  have hb : r ≤ n := by omega
  let l : Fin s ↪ Fin k := ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩
  let d : Fin r ↪ Fin k := ⟨fun j => e (.inr j), fun _ _ h => Sum.inr.inj (e.injective h)⟩
  obtain ⟨τ, ht⟩ := recode hkn hs l
  obtain ⟨σ, hu⟩ := recode hkn hb d
  let ψ : (Fin k → Fin n) ≃ (Fin s → Fin n) × (Fin r → Fin n) :=
    (Equiv.arrowCongr e.symm (Equiv.refl (Fin n))).trans
      ((Equiv.sumArrowEquivProdArrow (Fin s) (Fin r) (Fin n)).trans
        (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) τ)
          (Equiv.arrowCongr (Equiv.refl _) σ)))
  have hcount (p : Fin k → Fin n) :
      activeCycleCount E (ambientParent p) =
        activeCycleCount A (ambientParent (ψ p).1) + activeCycleCount B (ambientParent (ψ p).2) :=
    active_count_join e (active_recode hkn hs l τ ht hA hl p)
      (active_recode hkn hb d σ hu hB hr p) hc
  unfold ambientAlphaScore
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ψ _ _ ?_
  intro p
  rw [hcount, pow_add, show (n:ℝ)^k = (n:ℝ)^s * (n:ℝ)^r by rw [← pow_add, hsr]]
  simp only [one_div, mul_inv]
  ring

end
end TongWorld.TemporalSelection
