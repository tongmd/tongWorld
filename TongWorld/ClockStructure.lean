import TongWorld.Time

/-! # Existence and uniqueness of shared clocks

These deductions use explicit algebraic, continuity, and orientation hypotheses.
They do not infer clock semantics or stationarity from a low-rank matrix. -/

namespace TongWorld

/-- Vanishing minors and a nonzero pivot give an explicit common clock.
The reference process has unit rate and its response supplies the duration. -/
theorem shared_clock_of_minors {A I : Type*} (M : A → I → ℝ)
    (a₀ : A) (i₀ : I) (hp : M a₀ i₀ ≠ 0)
    (h : ∀ a b i j, M a i * M b j - M a j * M b i = 0) :
    ∀ a i, M a i = (M a i₀ / M a₀ i₀) * M a₀ i := by
  intro a i
  calc
    M a i = (M a i₀ * M a₀ i) / M a₀ i₀ :=
      (eq_div_iff hp).2 (by nlinarith [h a a₀ i i₀])
    _ = (M a i₀ / M a₀ i₀) * M a₀ i := by ring

/-- Every nonzero rank-one matrix has only one factorization up to a nonzero
scalar. The scalar acts reciprocally on the common duration. -/
theorem shared_clock_unique_scale {A I : Type*} (M : A → I → ℝ)
    (r r' : A → ℝ) (t t' : I → ℝ) (a₀ : A) (i₀ : I)
    (hp : M a₀ i₀ ≠ 0)
    (h : ∀ a i, M a i = r a * t i)
    (h' : ∀ a i, M a i = r' a * t' i) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ a, r' a = c * r a) ∧
      (∀ i, t' i = t i / c) ∧
      (0 < r a₀ → 0 < r' a₀ → 0 < c) := by
  have hr : r a₀ ≠ 0 := by
    intro hz
    apply hp
    simpa [hz] using h a₀ i₀
  have hr' : r' a₀ ≠ 0 := by
    intro hz
    apply hp
    simpa [hz] using h' a₀ i₀
  have ht' : t' i₀ ≠ 0 := by
    intro hz
    apply hp
    simpa [hz] using h' a₀ i₀
  have he : ∀ a i, r a * t i = r' a * t' i := by
    intro a i
    rw [← h, h']
  refine ⟨r' a₀ / r a₀, div_ne_zero hr' hr, ?_, ?_, ?_⟩
  · intro a
    apply (mul_right_cancel₀ ht')
    rw [← he a i₀]
    calc
      r a * t i₀ = r a * (r' a₀ * t' i₀ / r a₀) := by
        congr 1
        exact (eq_div_iff hr).2 (by nlinarith [he a₀ i₀])
      _ = (r' a₀ / r a₀ * r a) * t' i₀ := by ring
  · intro i
    apply (eq_div_iff (div_ne_zero hr' hr)).2
    apply (mul_right_cancel₀ hr)
    field_simp
    nlinarith [he a₀ i]
  · intro hpos hpos'
    exact div_pos hpos' hpos

/-- Partial interval additivity and positive orientation can be inherited from
the reference row. Nonnegative durations include zero intervals, and a relation
for composition allows a finite sample of intervals. These are independent of minors. -/
theorem shared_clock_additive_positive {A I : Type*} (M : A → I → ℝ)
    (a₀ : A) (i₀ : I) (join : I → I → I → Prop)
    (hp : 0 < M a₀ i₀)
    (hminor : ∀ a b i j, M a i * M b j - M a j * M b i = 0)
    (hrow : ∀ i, 0 ≤ M a₀ i)
    (hcol : ∀ a, 0 < M a i₀)
    (hadd : ∀ i j k, join i j k → M a₀ k = M a₀ i + M a₀ j) :
    ∃ r : A → ℝ, ∃ t : I → ℝ,
      (∀ a, 0 < r a) ∧ (∀ i, 0 ≤ t i) ∧
      (∀ a i, M a i = r a * t i) ∧
      (∀ i j k, join i j k → t k = t i + t j) := by
  refine ⟨fun a => M a i₀ / M a₀ i₀, M a₀, ?_, hrow, ?_, hadd⟩
  · intro a
    exact div_pos (hcol a) hp
  · exact shared_clock_of_minors M a₀ i₀ hp.ne' hminor

/-- Continuity rules out pathological Cauchy solutions: stationary increments
on the entire real line determine an affine clock, including its coefficients. -/
theorem continuous_stationary_clock_affine (f : ℝ → ℝ)
    (hf : Continuous f)
    (h : ∀ x y, f (x + y) - f x = f y - f 0) :
    ∀ x, f x = (f 1 - f 0) * x + f 0 := by
  let g : ℝ →+ ℝ :=
    { toFun := fun x => f x - f 0
      map_zero' := sub_self _
      map_add' := stationary_increment_additive f h }
  have hg : Continuous g := hf.sub continuous_const
  intro x
  have hs := map_real_smul g hg x (1 : ℝ)
  change f (x * 1) - f 0 = x * (f 1 - f 0) at hs
  simp only [mul_one] at hs
  nlinarith

/-- Strictly increasing continuous stationary clocks have a positive scale.
Thus their only remaining freedoms are the origin and a positive unit. -/
theorem increasing_stationary_clock (f : ℝ → ℝ)
    (hf : Continuous f) (hi : StrictMono f)
    (h : ∀ x y, f (x + y) - f x = f y - f 0) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b := by
  refine ⟨f 1 - f 0, f 0, sub_pos.mpr (hi (by norm_num)), ?_⟩
  exact continuous_stationary_clock_affine f hf h

/-- A finite acyclic dependency graph admits an attained, feasible longest-path
labeling, which is pointwise below every feasible labeling. Unlike a conditional
minimality lemma, this constructs the labeling from acyclicity. -/
theorem finite_dag_longest_paths {V : Type*} [Fintype V]
    (edge : V → V → Prop)
    (hacyclic : ∀ v, ¬ Relation.TransGen edge v v) :
    ∃ depth : V → ℕ,
      (∀ v, DependencyPath edge v (depth v)) ∧
      (∀ u v, edge u v → depth u + 1 ≤ depth v) ∧
      (∀ label : V → ℕ,
        (∀ u v, edge u v → label u + 1 ≤ label v) →
        (∀ v, depth v ≤ label v) ∧ Finset.univ.sup depth ≤ Finset.univ.sup label) := by
  classical
  letI : IsStrictOrder V (Relation.TransGen edge) :=
    { irrefl := hacyclic
      trans := fun _ _ _ => Relation.TransGen.trans }
  have hwf' : WellFounded (Relation.TransGen edge) :=
    Set.wellFoundedOn_univ.mp Set.finite_univ.wellFoundedOn
  have hwf : WellFounded edge :=
    Subrelation.wf (fun h => Relation.TransGen.single h) hwf'
  have hmax : ∀ v, ∃ n, DependencyPath edge v n ∧
      ∀ m, DependencyPath edge v m → m ≤ n := by
    intro v
    induction v using hwf.induction with
    | h v ih =>
      let f : V → ℕ := fun u =>
        if h : edge u v then (ih u h).choose + 1 else 0
      refine ⟨Finset.univ.sup f, ?_, ?_⟩
      · have hs := Finset.sup_mem_of_nonempty (f := f)
          (show (Finset.univ : Finset V).Nonempty from ⟨v, Finset.mem_univ v⟩)
        obtain ⟨u, hu, he⟩ := hs
        by_cases huv : edge u v
        · have hp := DependencyPath.extend (ih u huv).choose_spec.1 huv
          have he' : (ih u huv).choose + 1 = Finset.univ.sup f := by
            simpa [f, huv] using he
          exact he' ▸ hp
        · have he' : Finset.univ.sup f = 0 := by
            simpa [f, huv] using he.symm
          rw [he']
          exact DependencyPath.source v
      · intro m hp
        cases hp with
        | source => exact Nat.zero_le _
        | @extend u v n hp huv =>
          have hn := (ih u huv).choose_spec.2 n hp
          have hu : f u ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ u)
          have hu' : (ih u huv).choose + 1 ≤ Finset.univ.sup f := by
            simpa only [f, dif_pos huv] using hu
          exact (Nat.succ_le_succ hn).trans hu'
  let depth : V → ℕ := fun v => (hmax v).choose
  have hatt : ∀ v, DependencyPath edge v (depth v) :=
    fun v => (hmax v).choose_spec.1
  refine ⟨depth, hatt, ?_, ?_⟩
  · intro u v huv
    exact (hmax v).choose_spec.2 _ (DependencyPath.extend (hatt u) huv)
  · intro label hlabel
    have hm := minimal_logical_depth depth label hatt hlabel
    exact ⟨hm, Finset.sup_mono_fun (fun v _ => hm v)⟩

end TongWorld
