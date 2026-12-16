import TongWorld.Time

/-! # When a dependency graph admits natural-valued logical time -/

namespace TongWorld

variable {V : Type*} {edge : V → V → Prop}

/-- A longest incoming path at each vertex gives the minimal schedule.
No uniform bound on the lengths and no finiteness of the graph is required. -/
theorem incoming_path_schedule
    (h : ∀ v, BddAbove {n : ℕ | DependencyPath edge v n}) :
    ∃ depth : V → ℕ,
      (∀ v, DependencyPath edge v (depth v)) ∧
      (∀ u v, edge u v → depth u + 1 ≤ depth v) ∧
      ∀ t : V → ℕ, (∀ u v, edge u v → t u + 1 ≤ t v) → ∀ v, depth v ≤ t v := by
  let depth := fun v => sSup {n : ℕ | DependencyPath edge v n}
  have ha : ∀ v, DependencyPath edge v (depth v) :=
    fun v => Nat.sSup_mem ⟨0,DependencyPath.source v⟩ (h v)
  refine ⟨depth,ha,?_,fun t ht => minimal_logical_depth depth t ha ht⟩
  exact fun u v e => le_csSup (h v) ((ha u).extend e)

theorem logical_depth_iff (edge : V → V → Prop) :
    (∃ t : V → ℕ, ∀ u v, edge u v → t u + 1 ≤ t v) ↔
    ∀ v, BddAbove {n : ℕ | DependencyPath edge v n} := by
  constructor
  · rintro ⟨t,ht⟩ v
    exact ⟨t v,fun _ hn => path_depth_bound t ht hn⟩
  · intro h
    obtain ⟨t,_,ht,_⟩ := incoming_path_schedule h
    exact ⟨t,ht⟩

theorem deadline_iff (edge : V → V → Prop) (B : ℕ) :
    (∃ t : V → ℕ, (∀ u v, edge u v → t u + 1 ≤ t v) ∧ ∀ v, t v ≤ B) ↔
    ∀ v n, DependencyPath edge v n → n ≤ B := by
  constructor
  · rintro ⟨t,ht,hB⟩ v n hp
    exact (path_depth_bound t ht hp).trans (hB v)
  · intro h
    have hb : ∀ v, BddAbove {n : ℕ | DependencyPath edge v n} :=
      fun v => ⟨B,fun n => h v n⟩
    obtain ⟨t,ha,ht,_⟩ := incoming_path_schedule hb
    exact ⟨t,ht,fun v => h v (t v) (ha v)⟩

/-- At a nonsource a predecessor actually attains the maximum. -/
theorem depth_predecessor (t : V → ℕ) (ha : ∀ v, DependencyPath edge v (t v))
    (ht : ∀ u v, edge u v → t u + 1 ≤ t v) (v : V) :
    (t v = 0 ∧ ∀ u, ¬ edge u v) ∨
      ∃ u, edge u v ∧ t v = t u + 1 ∧ ∀ w, edge w v → t w ≤ t u := by
  have hp : ∀ n, DependencyPath edge v n → n = t v →
      (t v = 0 ∧ ∀ u, ¬ edge u v) ∨
        ∃ u, edge u v ∧ t v = t u + 1 ∧ ∀ w, edge w v → t w ≤ t u := by
    intro n p
    cases p with
    | source =>
      intro h
      exact Or.inl ⟨h.symm,fun u hu => by have := ht u v hu; omega⟩
    | @extend u _ k p e =>
      intro h
      have := path_depth_bound t ht p
      have h' := ht u v e
      refine Or.inr ⟨u,e,by omega,?_⟩
      intro w hw
      have := ht w v hw
      omega
  exact hp _ (ha v) rfl

/-- The reverse successor relation is acyclic but vertex zero has
incoming paths of every finite length. -/
theorem reverse_chain_obstruction :
    (∀ v : ℕ, ¬ Relation.TransGen (fun u w => u = w+1) v v) ∧
    ¬ ∃ t : ℕ → ℕ, ∀ u v, u = v+1 → t u + 1 ≤ t v := by
  have dec : ∀ u v : ℕ, Relation.TransGen (fun a b => a = b+1) u v → v < u := by
    intro u v h
    induction h with
    | single h => omega
    | tail _ h ih => omega
  refine ⟨fun v h => (lt_irrefl v) (dec v v h),?_⟩
  rintro ⟨t,ht⟩
  have hpath (k v : ℕ) : DependencyPath (fun a b => a = b+1) v k := by
    induction k generalizing v with
    | zero => exact DependencyPath.source v
    | succ k ih => exact (ih (v+1)).extend rfl
  exact (Nat.not_succ_le_self (t 0)) (path_depth_bound t ht (hpath (t 0+1) 0))

end TongWorld
