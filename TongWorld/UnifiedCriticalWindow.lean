import TongWorld.ObserverMeasureAndGroupUniversality
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Critical scaling for observer moments and the stability of SCC renewal. -/

namespace TongWorld.TemporalSelection

open scoped BigOperators Topology
open Filter

section Action

variable (Γ Ω : Type*) [Group Γ] [Fintype Γ] [DecidableEq Γ]
  [Fintype Ω] [DecidableEq Ω] [MulAction Γ Ω]

noncomputable def kappaEff (α : ℝ) : ℝ :=
  1 - cycleMeasureFactor Γ Ω α

noncomputable def burnsideEntropyAmplitude : ℝ :=
  (1 / (Fintype.card Γ : ℝ)) *
    ∑ g : Γ, if fixCount Ω g = 0 then 0 else
      (fixCount Ω g : ℝ) * Real.log (fixCount Ω g : ℝ)

noncomputable def critScaleCoeff (α : ℝ) : ℝ :=
  1 / kappaEff Γ Ω α

omit [Fintype Γ] [DecidableEq Γ] in
private theorem fixCount_identity : fixCount Ω (1 : Γ) = Fintype.card Ω := by
  simp [fixCount]

theorem kappaEff_zero : kappaEff Γ Ω 0 = kappa Γ Ω := by
  rw [kappaEff, cycleMeasureFactor_zero, sub_sub_cancel]

omit [DecidableEq Γ] in
theorem kappaEff_pos_lt_one_of_lt_one [MulAction.IsPretransitive Γ Ω]
    (hΩ : 2 ≤ Fintype.card Ω) {α : ℝ} (hα : α < 1) :
    0 < kappaEff Γ Ω α ∧ kappaEff Γ Ω α < 1 := by
  have hsize : 0 < Fintype.card Ω := by omega
  have hfactor : 0 < cycleMeasureFactor Γ Ω α := by
    unfold cycleMeasureFactor
    apply mul_pos (one_div_pos.mpr (by exact_mod_cast Fintype.card_pos (α := Γ)))
    apply Finset.sum_pos' (fun g _ => by split_ifs <;> positivity)
    refine ⟨1, Finset.mem_univ _, ?_⟩
    rw [fixCount_identity Γ Ω, if_neg hsize.ne']
    exact Real.rpow_pos_of_pos (by exact_mod_cast hsize) _
  exact ⟨sub_pos.mpr (cycleMeasureFactor_lt_one_of_lt_one Γ Ω hΩ hα), by
    unfold kappaEff
    linarith⟩

omit [DecidableEq Γ] in
theorem burnsideEntropyAmplitude_pos (hΩ : 2 ≤ Fintype.card Ω) :
    0 < burnsideEntropyAmplitude Γ Ω := by
  have hsize : 1 < Fintype.card Ω := by omega
  unfold burnsideEntropyAmplitude
  apply mul_pos (one_div_pos.mpr (by exact_mod_cast Fintype.card_pos (α := Γ)))
  apply Finset.sum_pos'
  · intro g _
    split_ifs with hg
    · exact le_rfl
    · have h : (1 : ℝ) ≤ fixCount Ω g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
      exact mul_nonneg (by positivity) (Real.log_nonneg h)
  · refine ⟨1, Finset.mem_univ _, ?_⟩
    rw [fixCount_identity Γ Ω, if_neg (by omega)]
    have h : (1 : ℝ) < Fintype.card Ω := by exact_mod_cast hsize
    exact mul_pos (by linarith) (Real.log_pos h)

omit [DecidableEq Γ] in
theorem cycleMeasureFactor_hasDerivAt_one :
    HasDerivAt (cycleMeasureFactor Γ Ω) (burnsideEntropyAmplitude Γ Ω) 1 := by
  unfold cycleMeasureFactor burnsideEntropyAmplitude
  apply HasDerivAt.const_mul
  apply HasDerivAt.sum
  intro g _
  by_cases hg : fixCount Ω g = 0
  · simpa [hg] using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  · have hp : (0 : ℝ) < fixCount Ω g := by exact_mod_cast Nat.pos_of_ne_zero hg
    simpa [hg, mul_comm] using (Real.hasStrictDerivAt_const_rpow hp 1).hasDerivAt

omit [DecidableEq Γ] in
theorem kappaEff_critical_asymptotic [MulAction.IsPretransitive Γ Ω]
    (hΩ : 2 ≤ Fintype.card Ω) :
    Tendsto (fun α => kappaEff Γ Ω α / (1 - α)) (𝓝[Set.Iio 1] 1)
      (𝓝 (burnsideEntropyAmplitude Γ Ω)) := by
  letI : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have h := (hasDerivAt_iff_tendsto_slope.mp (cycleMeasureFactor_hasDerivAt_one Γ Ω)).mono_left
    (nhdsWithin_mono _ (show Set.Iio (1 : ℝ) ⊆ {1}ᶜ from fun _ hx =>
      (Set.mem_Iio.mp hx).ne))
  convert h using 1
  ext α
  rw [slope_fun_def_field, cycleMeasureFactor_one Γ Ω, kappaEff]
  rw [← neg_sub (cycleMeasureFactor Γ Ω α) 1, ← neg_sub α 1, neg_div_neg_eq]

omit [DecidableEq Γ] in
theorem critScaleCoeff_critical_asymptotic [MulAction.IsPretransitive Γ Ω]
    (hΩ : 2 ≤ Fintype.card Ω) :
    Tendsto (fun α => (1 - α) * critScaleCoeff Γ Ω α) (𝓝[Set.Iio 1] 1)
      (𝓝 (1 / burnsideEntropyAmplitude Γ Ω)) := by
  simpa [critScaleCoeff, div_eq_mul_inv, mul_assoc] using
    (kappaEff_critical_asymptotic Γ Ω hΩ).inv₀ (burnsideEntropyAmplitude_pos Γ Ω hΩ).ne'

omit [DecidableEq Γ] in
theorem burnsideEntropyAmplitude_eq_kl :
    burnsideEntropyAmplitude Γ Ω =
      ∑ g : Γ, let p := (fixCount Ω g : ℝ) / (Fintype.card Γ : ℝ)
                if p = 0 then 0 else p * Real.log (p / (1 / (Fintype.card Γ : ℝ))) := by
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Γ)
  rw [burnsideEntropyAmplitude, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : fixCount Ω g = 0
  · simp [h]
  · have hfix : (fixCount Ω g : ℝ) ≠ 0 := by exact_mod_cast h
    simp only [h, if_false, div_ne_zero hfix hΓ]
    have hratio : ((fixCount Ω g : ℝ) / Fintype.card Γ) / (1 / Fintype.card Γ) =
        (fixCount Ω g : ℝ) := by field_simp
    rw [hratio]
    ring

end Action

theorem zmod_burnsideEntropyAmplitude (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    burnsideEntropyAmplitude (Multiplicative (ZMod q)) (ZMod q) = Real.log (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  apply HasDerivAt.unique (cycleMeasureFactor_hasDerivAt_one _ _)
  have hInner : HasDerivAt (fun α : ℝ => α - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
  have h := (Real.hasStrictDerivAt_const_rpow hqR ((fun α : ℝ => α - 1) 1)).hasDerivAt.comp
    (h := fun α : ℝ => α - 1) (1 : ℝ) hInner
  rw [show cycleMeasureFactor (Multiplicative (ZMod q)) (ZMod q) =
      fun α => (q : ℝ) ^ (α - 1) from funext (zmod_cycleMeasureFactor_closed_form q)]
  simpa [Function.comp_def] using h

/-- A source is an entire component with all its boundary edges outgoing. -/
def IsSourceSCC {V : Type*} [Fintype V] (E : V → V → Prop) (S : Finset V) : Prop :=
  (∃ v, S = sccVertices E v) ∧ ∀ u ∈ S, ∀ v ∉ S, E u v

theorem tournament_unique_source_scc {V : Type*} [Fintype V] [Nonempty V]
    {E : V → V → Prop} (hE : IsTournament E) :
    ∃! S, IsSourceSCC E S := by
  classical
  obtain ⟨hrefl, hanti, htrans⟩ := condensation_is_partial_order E
  letI : PartialOrder (SCCQuotient E) :=
    { le := CondensationLe E
      le_refl := fun a => hrefl a
      le_trans := fun _ _ _ h k => htrans h k
      le_antisymm := fun _ _ h k => hanti h k }
  letI : Nonempty (SCCQuotient E) := ⟨Quotient.mk _ (Classical.choice ‹Nonempty V›)⟩
  obtain ⟨a, _, hmin⟩ := Finset.exists_minimal
    (Finset.univ : Finset (SCCQuotient E)) Finset.univ_nonempty
  obtain ⟨u, rfl⟩ := Quotient.exists_rep a
  have hu : u ∈ sccVertices E u := mem_sccVertices.mpr ⟨.refl, .refl⟩
  have hout : ∀ x ∈ sccVertices E u, ∀ y ∉ sccVertices E u, E x y := by
    intro x hx y hy
    have hs := mem_sccVertices.mp hx
    have hne : x ≠ y := fun h => hy (h ▸ hx)
    rcases hE.2.2 x y hne with h | h
    · exact h
    · exfalso
      apply hmin (Quotient.mk (sccSetoid E) y) (Finset.mem_univ _)
      apply lt_of_le_of_ne
      · exact (Relation.ReflTransGen.single h).trans hs.2
      · intro he
        exact hy (mem_sccVertices.mpr ⟨(Quotient.exact he : SameSCC E y u).2,
          (Quotient.exact he : SameSCC E y u).1⟩)
  refine ⟨sccVertices E u, ⟨⟨u, rfl⟩, hout⟩, ?_⟩
  rintro S ⟨⟨v, rfl⟩, hv⟩
  have hvv : v ∈ sccVertices E v := mem_sccVertices.mpr ⟨.refl, .refl⟩
  have huv : SameSCC E u v := by
    by_contra hn
    have hnotv : v ∉ sccVertices E u := fun h => hn (mem_sccVertices.mp h)
    have hnotu : u ∉ sccVertices E v := fun h =>
      hn ⟨(mem_sccVertices.mp h).2, (mem_sccVertices.mp h).1⟩
    exact hn ⟨.single (hout u hu v hnotv), .single (hv v hvv u hnotu)⟩
  ext x
  simp only [mem_sccVertices]
  exact ⟨fun h => (sccSetoid E).iseqv.trans huv h,
    fun h => (sccSetoid E).iseqv.trans ((sccSetoid E).iseqv.symm huv) h⟩

/-- Every SCC of an active subgraph stays on one side of a source cut. -/
theorem source_scc_active_component_stays_on_one_side {V : Type*} [Fintype V]
    {E R : V → V → Prop} (hE : IsTournament E) (hR : ∀ u v, R u v → E u v)
    {S : Finset V} (hS : IsSourceSCC E S) {u v : V} (h : SameSCC R u v) :
    u ∈ S ↔ v ∈ S := by
  have hback {x y : V} (hxy : Reaches R x y) : y ∈ S → x ∈ S := by
    induction hxy with
    | refl => exact id
    | @tail y z _ hyz ih =>
      intro hz
      apply ih
      by_contra hny
      exact hE.2.1 _ _ (hS.2 z hz y hny) (hR y z hyz)
  exact ⟨hback h.2, hback h.1⟩

theorem full_ensemble_critical_threshold_sharp :
    Tendsto (fun t : ℝ => Real.exp (-Real.exp (-t) / 3)) atTop (nhds 1) ∧
    Tendsto (fun t : ℝ => Real.exp (-Real.exp (-t) / 3)) atBot (nhds 0) := by
  constructor
  · have h := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp (h.neg.div_const 3))
  · have h := Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have h' : Tendsto (fun t : ℝ => Real.exp (-t) / 3) atBot atTop :=
      h.atTop_div_const (show (0 : ℝ) < 3 by norm_num)
    simpa only [Function.comp_apply, neg_div] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h')

/-- The singleton and trimer renewal is stable under a nonnegative remainder.
The remainder at step `k+1` is bounded by the total weight of large components
times the preceding partition function. -/
theorem renewal_excess_bound {a r : ℕ → ℝ} {z S : ℝ}
    (hz : 0 ≤ z) (hS : 0 ≤ S) (hnon : ∀ k, 0 ≤ a k) (h0 : a 0 = 1)
    (hr : ∀ k, 0 ≤ r (k + 1) ∧ r (k + 1) ≤ S * a k)
    (ha : ∀ k, a (k + 1) =
      a k + (if 2 ≤ k then z * a (k - 2) else 0) + r (k + 1)) :
    Monotone a ∧ ∀ k, hardTrimerZ z k ≤ a k ∧
      a k - hardTrimerZ z k ≤ (k : ℝ) * S * Real.exp ((k : ℝ) * (z + S)) := by
  let R := 1 + z + S
  let b := hardTrimerZ z
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hb : ∀ k, b (k + 1) = b k + (if 2 ≤ k then z * b (k - 2) else 0) := by
    intro k
    rcases k with _ | (_ | k)
    · simp [b, (hardTrimerZ_initial z).1, (hardTrimerZ_initial z).2.1]
    · simp [b, (hardTrimerZ_initial z).2.1, (hardTrimerZ_initial z).2.2]
    · simpa [b, Nat.succ_eq_add_one, Nat.add_assoc] using hardTrimerZ_recurrence z k
  have hmono : Monotone a := by
    apply monotone_nat_of_le_succ
    intro k
    rw [ha]
    have hterm : 0 ≤ (if 2 ≤ k then z * a (k - 2) else 0) := by
      split_ifs
      · exact mul_nonneg hz (hnon _)
      · exact le_rfl
    linarith [(hr k).1]
  refine ⟨hmono, ?_⟩
  have hbounds (k : ℕ) : a k ≤ R^k ∧ 0 ≤ a k - b k ∧ a k - b k ≤ (k : ℝ) * S * R^k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simp [h0, b, (hardTrimerZ_initial z).1]
      | succ k =>
        obtain ⟨hk, hd, hdk⟩ := ih k (Nat.lt_succ_self k)
        have he : (if 2 ≤ k then z * a (k - 2) else 0) ≤ z * R^k := by
          split_ifs
          · exact mul_le_mul_of_nonneg_left ((hmono (Nat.sub_le ..)).trans hk) hz
          · positivity
        have herror :
            0 ≤ (if 2 ≤ k then z * a (k - 2) else 0) -
                (if 2 ≤ k then z * b (k - 2) else 0) ∧
            (if 2 ≤ k then z * a (k - 2) else 0) -
                (if 2 ≤ k then z * b (k - 2) else 0) ≤ z * ((k : ℝ) * S * R^k) := by
          split_ifs
          · obtain ⟨_, hp, hdelta⟩ := ih (k - 2) (Nat.lt_succ_of_le (Nat.sub_le ..))
            rw [← mul_sub]
            refine ⟨mul_nonneg hz hp, mul_le_mul_of_nonneg_left (hdelta.trans ?_) hz⟩
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 2) hS
            · exact pow_le_pow_right₀ hR (Nat.sub_le ..)
            · positivity
            · positivity
          · simp only [sub_self, le_refl, true_and]
            positivity
        have hrem := (hr k).2.trans (mul_le_mul_of_nonneg_left hk hS)
        have hsum :
            (k : ℝ) * S * R^k + z * ((k : ℝ) * S * R^k) + S * R^k ≤
              ((k + 1 : ℕ) : ℝ) * S * R^(k+1) := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ]
          have hgap : 0 ≤ (S * R^k) * (z + ((k : ℝ) + 1) * S) := by positivity
          calc
            _ ≤ _ + (S * R^k) * (z + ((k : ℝ) + 1) * S) := le_add_of_nonneg_right hgap
            _ = _ := by dsimp [R]; ring
        rw [ha, hb]
        refine ⟨?_, by linarith [(hr k).1, herror.1], by linarith [herror.2]⟩
        calc
          _ ≤ R^k + z * R^k + S * R^k := by linarith
          _ = R^(k+1) := by rw [pow_succ]; dsimp [R]; ring
  intro k
  obtain ⟨_, hle, herror⟩ := hbounds k
  refine ⟨by linarith, herror.trans ?_⟩
  have hbase : R ≤ Real.exp (z + S) := by
    have := Real.add_one_le_exp (z + S)
    dsimp [R]
    linarith
  rw [Real.exp_nat_mul]
  gcongr

/-- Transfer the modular Poisson limits through a vanishing renewal excess. -/
theorem renewal_poisson_limits {a z S : ℕ → ℝ} {μ : ℝ}
    (hz : ∀ n, 0 ≤ z n)
    (hfugacity : Tendsto (fun n : ℕ => (n : ℝ) * z n) atTop (nhds μ))
    (hlarge : Tendsto (fun n : ℕ => (n : ℝ) * S n) atTop (nhds 0))
    (hexcess : ∀ n, 0 ≤ a n - hardTrimerZ (z n) n ∧
      a n - hardTrimerZ (z n) n ≤ (n : ℝ) * S n * Real.exp ((n : ℝ) * (z n + S n))) :
    Tendsto (fun n => hardTrimerZ (z n) n / a n) atTop (nhds 1) ∧
    (∀ m : ℕ, Tendsto (fun n => ((n - 2 * m).choose m : ℝ) * z n ^ m / a n) atTop
      (nhds (Real.exp (-μ) * μ ^ m / (m.factorial : ℝ)))) ∧
    Tendsto (fun n => 1 / a n) atTop (nhds (Real.exp (-μ))) := by
  have hsum : Tendsto (fun n : ℕ => (n : ℝ) * (z n + S n)) atTop (nhds μ) := by
    simpa only [add_zero, mul_add] using hfugacity.add hlarge
  have hupper := hlarge.mul (Real.continuous_exp.continuousAt.tendsto.comp hsum)
  simp only [zero_mul, Function.comp_apply] at hupper
  have hgap : Tendsto (fun n => a n - hardTrimerZ (z n) n) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => (hexcess n).1) (fun n => (hexcess n).2)
  have hmod := hardTrimerZ_poisson_limit hz hfugacity
  have htotal : Tendsto a atTop (nhds (Real.exp μ)) := by
    simpa only [zero_add, sub_add_cancel] using hgap.add hmod
  have hpos := (Real.exp_pos μ).ne'
  refine ⟨?_, fun m => ?_, ?_⟩
  · simpa [hpos] using hmod.div htotal hpos
  · convert (hardTrimer_coefficient_poisson_limit m hfugacity).div htotal hpos using 1
    rw [Real.exp_neg]
    ring_nf
  · simpa only [Real.exp_neg, one_div] using htotal.inv₀ hpos

private def cycleLabelEquiv {Γ : Type*} [Group Γ] (L : ℕ) : (Fin (L+1) → Γ) ≃ Γ × (Fin L → Γ) where
  toFun g := (cycleProd g, fun i => g i.succ)
  invFun p := Fin.cons ((cycleProd p.2)⁻¹ * p.1) p.2
  left_inv g := by
    rw [← Fin.cons_self_tail g]
    simp [cycleProd, List.ofFn_cons, List.reverse_cons, List.prod_append, mul_assoc, Fin.tail]
    exact Fin.cons_self_tail g
  right_inv p := by
    simp [cycleProd, List.ofFn_cons, List.reverse_cons, List.prod_append, mul_assoc]

section ParentMoments

variable {V Γ Ω : Type*} [Fintype V] [DecidableEq V] [Group Γ]
  [Fintype Γ] [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [MulAction Γ Ω]

private noncomputable def fixedPointMoment (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) ^ α

private theorem fixedPointMoment_prod {I : Type*} (s : Finset I) (k : I → ℕ) (α : ℝ) :
    fixedPointMoment α (∏ i ∈ s, k i) = ∏ i ∈ s, fixedPointMoment α (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fixedPointMoment]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← ih]
    by_cases ha : k i = 0 <;> by_cases hb : (∏ i ∈ s, k i) = 0 <;>
      simp only [fixedPointMoment, Nat.mul_eq_zero, ha, hb, true_or, false_or, if_true, if_false,
        zero_mul, mul_zero, Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [Fintype V] [DecidableEq V] [Nonempty Ω] in
private theorem cycleMeasureFactor_uniform_labels (L : ℕ) (α : ℝ) :
    ((Fintype.card (Fin (L+1) → Γ) : ℝ)⁻¹ *
      ∑ g : Fin (L+1) → Γ, fixedPointMoment α (fixCount Ω (cycleProd g))) =
      cycleMeasureFactor Γ Ω α := by
  classical
  let e := cycleLabelEquiv (Γ := Γ) L
  have he := e.sum_comp (fun p => fixedPointMoment α (fixCount Ω p.1))
  change (∑ g : Fin (L+1) → Γ, fixedPointMoment α (fixCount Ω (cycleProd g))) = _ at he
  rw [he, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_mul, ← Finset.mul_sum,
    cycleMeasureFactor, one_div, fixedPointMoment]
  have hΓ : (Fintype.card (Fin L → Γ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Fin L → Γ)
  field_simp
  ring

private theorem parentMoment_of_cover {I : Type*} [Fintype I] {L : I → ℕ}
    (E : V → V → Prop) (reference : Ω) (parent : V → V) (α : ℝ)
    (b : (Σ i, Fin (L i+1)) ↪ V)
    (hcut : IsFeedbackVertexSet (activeGroupEdge E (fun v => (parent v, (1 : Γ))))
      (Finset.univ.map b))
    (hwrap : ∀ i, activeGroupEdge E (fun v => (parent v, (1 : Γ)))
      (b ⟨i, Fin.last (L i)⟩) (b ⟨i, 0⟩))
    (hstep : ∀ i (j : Fin (L i)), activeGroupEdge E (fun v => (parent v, (1 : Γ)))
      (b ⟨i,j.castSucc⟩) (b ⟨i,j.succ⟩)) :
    (Fintype.card (V → Γ) : ℝ)⁻¹ *
      (∑ g : V → Γ, if numFixedPoints E reference (fun v => (parent v, g v)) = 0 then 0
        else (numFixedPoints E reference (fun v => (parent v, g v)) : ℝ) ^ α) =
        cycleMeasureFactor Γ Ω α ^ Fintype.card I := by
  classical
  let A := ∀ i : I, Fin (L i+1) → Γ
  let B := {v // v ∉ Set.range b} → Γ
  let pos : (Σ i, Fin (L i+1)) ≃ Set.range b :=
    Equiv.ofBijective (fun k => ⟨b ⟨k.1, finRotate (L k.1+1) k.2⟩, ⟨_, rfl⟩⟩) (by
      constructor
      · rintro ⟨i,j⟩ ⟨k,l⟩ h
        exact (Equiv.sigmaCongrRight (fun i => finRotate (L i+1))).injective
          (b.injective (congrArg Subtype.val h))
      · rintro ⟨_, ⟨⟨i,j⟩, rfl⟩⟩
        refine ⟨⟨i, (finRotate (L i+1)).symm j⟩, Subtype.ext ?_⟩
        simp)
  let labels : (Set.range b → Γ) ≃ A :=
    { toFun := fun g i j => g (pos ⟨i,j⟩)
      invFun := fun g v => g (pos.symm v).1 (pos.symm v).2
      left_inv := fun g => funext fun v => congrArg g (pos.apply_symm_apply v)
      right_inv := fun g => funext fun i => funext fun j =>
        congrArg (fun k : Σ i, Fin (L i+1) => g k.1 k.2) (pos.symm_apply_apply ⟨i,j⟩) }
  let e : (V → Γ) ≃ A × B :=
    (Equiv.piEquivPiSubtypeProd (fun v : V => v ∈ Set.range b) (fun _ => Γ)).trans
      (Equiv.prodCongr labels (Equiv.refl B))
  let f (i : I) (g : Fin (L i+1) → Γ) :=
    fixedPointMoment α (fixCount Ω (cycleProd g))
  have hv (g : V → Γ) :
      fixedPointMoment α (numFixedPoints E reference (fun v => (parent v, g v))) =
        ∏ i : I, f i ((e g).1 i) := by
    rw [numFixedPoints_eq_cycle_product E reference (fun v => (parent v, g v)) b hcut hwrap hstep,
      fixedPointMoment_prod]
    rfl
  have hs : (∑ g : V → Γ, fixedPointMoment α
      (numFixedPoints E reference (fun v => (parent v, g v)))) =
      ∑ p : A × B, ∏ i : I, f i (p.1 i) := by
    simp_rw [hv]
    exact e.sum_comp (fun p : A × B => ∏ i : I, f i (p.1 i))
  change _ * (∑ g : V → Γ, fixedPointMoment α
    (numFixedPoints E reference (fun v => (parent v, g v)))) = _
  rw [hs, Fintype.card_congr e, Fintype.card_prod, Fintype.sum_prod_type]
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := B)
  simp only [Nat.cast_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum]
  rw [show (((Fintype.card A : ℝ) * Fintype.card B)⁻¹ * ((Fintype.card B : ℝ) *
      ∑ a : A, ∏ i, f i (a i))) =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∏ i, f i (a i) by field_simp; ring,
    ← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  simp_rw [f, cycleMeasureFactor_uniform_labels]
  simp


/-- A vertex-disjoint cover of all cycles of the chosen parent graph. -/
private structure ParentCycleCover (E : V → V → Prop) (parent : V → V) where
  Index : Type
  finiteIndex : Fintype Index
  length : Index → ℕ
  vertices : (Σ i, Fin (length i + 1)) ↪ V
  wrap : ∀ i, E (vertices ⟨i, Fin.last (length i)⟩) (vertices ⟨i, 0⟩) ∧
    parent (vertices ⟨i, 0⟩) = vertices ⟨i, Fin.last (length i)⟩
  step : ∀ i (j : Fin (length i)), E (vertices ⟨i, j.castSucc⟩) (vertices ⟨i, j.succ⟩) ∧
    parent (vertices ⟨i, j.succ⟩) = vertices ⟨i, j.castSucc⟩
  cut : letI := finiteIndex
    IsFeedbackVertexSet (fun u v => E u v ∧ parent v = u) (Finset.univ.map vertices)

private noncomputable def parentCycleCover (E : V → V → Prop) (parent : V → V) :
    ParentCycleCover E parent := by
  have h := group_active_cycle_count E (0 : ZMod 2)
    (fun v => (parent v, (1 : Multiplicative (ZMod 2))))
  exact Classical.choice (by
    obtain ⟨I, hI, length, vertices, wrap, step, cut, _⟩ := h
    exact ⟨⟨I, hI, length, vertices, wrap, step, cut⟩⟩)

/-- Active graph cycles depend only on the graph and chosen parents. -/
noncomputable def activeCycleCount (E : V → V → Prop) (parent : V → V) : ℕ :=
  let cover := parentCycleCover E parent
  @Fintype.card cover.Index cover.finiteIndex

private theorem parentMoment_activeCycleCount (E : V → V → Prop) (reference : Ω)
    (parent : V → V) (α : ℝ) :
    (Fintype.card (V → Γ) : ℝ)⁻¹ *
      (∑ g : V → Γ, fixedPointMoment α (numFixedPoints E reference (fun v => (parent v, g v)))) =
        cycleMeasureFactor Γ Ω α ^ activeCycleCount E parent := by
  let cover := parentCycleCover E parent
  letI := cover.finiteIndex
  exact parentMoment_of_cover E reference parent α cover.vertices cover.cut cover.wrap cover.step

omit [DecidableEq Ω] [Nonempty Ω] in
private theorem observerAlphaScore_parent_sum (E : V → V → Prop) (reference : Ω) (α : ℝ) :
    observerAlphaScore E reference Γ α =
      ∑ parent : V → V, (Fintype.card (V → V) : ℝ)⁻¹ *
        ((Fintype.card (V → Γ) : ℝ)⁻¹ *
          ∑ g : V → Γ, fixedPointMoment α (numFixedPoints E reference (fun v => (parent v, g v)))) := by
  classical
  let e := Equiv.arrowProdEquivProdArrow V (fun _ => V) (fun _ => Γ)
  let f (x : (V → V) × (V → Γ)) :=
    fixedPointMoment α (numFixedPoints E reference (fun v => (x.1 v, x.2 v)))
  change (∑ x : LocalGroupTrial V Γ, (Fintype.card (LocalGroupTrial V Γ) : ℝ)⁻¹ * f (e x)) = _
  rw [Fintype.card_congr e, Fintype.card_prod, ← Finset.mul_sum, e.sum_comp f, Fintype.sum_prod_type]
  simp only [Nat.cast_mul, mul_inv, ← Finset.mul_sum, mul_assoc, f]


theorem observerAlphaScore_eq_parent_cycle_moment (E : V → V → Prop) (reference : Ω) (α : ℝ) :
    observerAlphaScore E reference Γ α =
      ∑ p : V → V, (Fintype.card (V → V) : ℝ)⁻¹ *
        cycleMeasureFactor Γ Ω α ^ activeCycleCount E p := by
  rw [observerAlphaScore_parent_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [parentMoment_activeCycleCount E reference p α]

noncomputable def expectedActiveCycles (E : V → V → Prop) : ℝ :=
  ∑ p : V → V, (Fintype.card (V → V) : ℝ)⁻¹ *
    (activeCycleCount E p : ℝ)

private noncomputable def ambientParent {k n : ℕ} (p : Fin k → Fin n) (v : Fin k) : Fin k :=
  if h : (p v).val < k then ⟨(p v).val, h⟩ else v

/-- An ambient parent outside the component is replaced by an inactive self choice.
For loopless graphs this preserves precisely the active edges. -/
noncomputable def ambientAlphaScore {k : ℕ} (n : ℕ) (κ : ℝ) (E : Fin k → Fin k → Prop) : ℝ :=
  ∑ p : Fin k → Fin n, (1 / (n : ℝ)^k) *
    (1 - κ) ^ activeCycleCount E (ambientParent p)

theorem ambientAlphaScore_eq_observerAlphaScore {n : ℕ} (E : Fin n → Fin n → Prop)
    (reference : Ω) (α : ℝ) :
    ambientAlphaScore n (kappaEff Γ Ω α) E = observerAlphaScore E reference Γ α := by
  rw [observerAlphaScore_eq_parent_cycle_moment, ambientAlphaScore, kappaEff, sub_sub_cancel]
  have hparent (p : Fin n → Fin n) : ambientParent p = p := by
    funext v
    unfold ambientParent
    exact dif_pos (p v).isLt
  simp only [hparent, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, one_div]

end ParentMoments

private theorem activeCycleCount_pos_of_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} {p : V → V} {T : Finset V}
    (h : IsDirectedTriangle (fun u v => E u v ∧ p v = u) T) :
    0 < activeCycleCount E p := by
  let cover := parentCycleCover E p
  letI := cover.finiteIndex
  change 0 < Fintype.card cover.Index
  by_contra! hcard
  letI : IsEmpty cover.Index := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
  have hempty : (Finset.univ.map cover.vertices : Finset V) = ∅ := by simp
  have hcut := cover.cut
  rw [hempty] at hcut
  obtain ⟨_, a, b, c, _, hab, hbc, hca⟩ := h
  exact hcut a (((Relation.TransGen.single ⟨hab, Finset.not_mem_empty _⟩).tail
    ⟨hbc, Finset.not_mem_empty _⟩).tail ⟨hca, Finset.not_mem_empty _⟩)

/-- A supported triangle activates exactly when all three parent coordinates are pinned. -/
private theorem triangle_parent_pins {V : Type*} [DecidableEq V]
    {E : V → V → Prop} (hE : IsTournament E) {T : Finset V} (hT : IsDirectedTriangle E T) :
    ∃ a : V → V, ∀ p : V → V,
      IsDirectedTriangle (fun u v => E u v ∧ p v = u) T ↔ ∀ v ∈ T, p v = a v := by
  obtain ⟨_,a,b,c,rfl,hab,hbc,hca⟩ := hT
  obtain ⟨hneab,hnebc,hneca⟩ := triangle_vertices_distinct E hE hab hbc hca
  let pin (v : V) := if v = a then c else if v = b then a else b
  have ha : pin a = c := by simp [pin]
  have hb : pin b = a := by simp [pin, hneab.symm]
  have hc : pin c = b := by simp [pin, hneca, hnebc.symm]
  have incoming (u v : V) (hu : u ∈ ({a,b,c} : Finset V))
      (hv : v ∈ ({a,b,c} : Finset V)) (he : E u v) : u = pin v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | exact (hE.1 _ he).elim | exact (hE.2.1 _ _ hab he).elim |
      exact (hE.2.1 _ _ hbc he).elim | exact (hE.2.1 _ _ hca he).elim |
      simp [ha,hb,hc]
  refine ⟨pin, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨_,i,j,k,he,hi,hj,hk⟩ v hv
    have h' := hv
    rw [he] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hk.2.trans (incoming k v (by rw [he]; simp) h' hk.1)
    · exact hi.2.trans (incoming i v (by rw [he]; simp) h' hi.1)
    · exact hj.2.trans (incoming j v (by rw [he]; simp) h' hj.1)
  · intro hp
    exact ⟨by simp [hneab,hnebc,hneca.symm],a,b,c,rfl,
      ⟨hab,(hp b (by simp)).trans hb⟩,⟨hbc,(hp c (by simp)).trans hc⟩,
      ⟨hca,(hp a (by simp)).trans ha⟩⟩

private theorem activeTriangles_disjoint {V : Type*} [DecidableEq V]
    {R : V → V → Prop} (hunique : ∀ u u' v, R u v → R u' v → u = u')
    {T U : Finset V} (hT : IsDirectedTriangle R T) (hU : IsDirectedTriangle R U)
    (hne : T ≠ U) : Disjoint T U := by
  have hclosed {u v : V} (he : R u v) (hv : v ∈ U) : u ∈ U := by
    obtain ⟨_,a,b,c,rfl,hab,hbc,hca⟩ := hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hunique _ _ _ he hca]; simp
    · rw [hunique _ _ _ he hab]; simp
    · rw [hunique _ _ _ he hbc]; simp
  have hclosed' {u v : V} (h : Reaches R u v) : v ∈ U → u ∈ U := by
    induction h with
    | refl => exact id
    | tail _ hr ih => exact fun hm => ih (hclosed hr hm)
  apply Finset.disjoint_left.mpr
  intro w hwT hwU
  have hsub : T ⊆ U := fun v hv =>
    hclosed' (directedTriangle_vertices_sameSCC hT hv hwT).1 hwU
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hT.1,hU.1]))

private theorem ambientParent_pin {k n : ℕ} (hkn : k ≤ n) (p : Fin k → Fin n)
    {u v : Fin k} (hne : u ≠ v) :
    ambientParent p v = u ↔ p v = Fin.castLE hkn u := by
  unfold ambientParent
  split_ifs with h
  · exact ⟨fun he => Fin.ext (congrArg (fun x : Fin k => x.val) he),
      fun he => Fin.ext (congrArg (fun x : Fin n => x.val) he)⟩
  · exact ⟨fun he => (hne he.symm).elim, fun he => (h (he ▸ u.isLt)).elim⟩

private theorem finiteEventMass_parent_pins {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Nonempty A]
    (T : Finset V) (a : V → A) :
    finiteEventMass (fun _ : V → A => (Fintype.card (V → A) : ℝ)⁻¹)
      (fun p => ∀ v ∈ T, p v = a v) =
      ((Fintype.card A : ℝ) ^ T.card)⁻¹ := by
  classical
  let P := {v : V // v ∈ T}
  let Q := {v : V // v ∉ T}
  let e : (V → A) ≃ (P → A) × (Q → A) :=
    Equiv.piEquivPiSubtypeProd (fun v : V => v ∈ T) (fun _ => A)
  let fixed : P → A := fun v => a v
  let f : (P → A) × (Q → A) → ℝ := fun p => if p.1 = fixed then 1 else 0
  have he (p : V → A) : ((e p).1 = fixed) ↔ ∀ v ∈ T, p v = a v :=
    ⟨fun h v hv => congrFun h ⟨v,hv⟩, fun h => funext fun v => h v v.property⟩
  have hsum : finiteEventMass (fun _ : V → A => (Fintype.card (V → A) : ℝ)⁻¹)
      (fun p => ∀ v ∈ T, p v = a v) =
      (Fintype.card (V → A) : ℝ)⁻¹ * ∑ p : V → A, f (e p) := by
    rw [finiteEventMass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : ∀ v ∈ T, p v = a v <;> simp [f, he, h]
  rw [hsum, e.sum_comp f, Fintype.card_congr e, Fintype.card_prod, Fintype.sum_prod_type, Finset.sum_comm]
  have hsingle : (∑ x : P → A, if x = fixed then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single fixed]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  simp only [f, hsingle, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_mul,
    mul_one]
  have hQ : (Fintype.card (Q → A) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Q → A)
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hQ, mul_one, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]

private def ambientTriangleActive {k n : ℕ} (E : Fin k → Fin k → Prop) (T : Finset (Fin k))
    (p : Fin k → Fin n) : Prop :=
  IsDirectedTriangle (fun u v => E u v ∧ ambientParent p v = u) T

private theorem ambient_triangle_pins {k n : ℕ} (hkn : k ≤ n)
    {E : Fin k → Fin k → Prop} (hE : IsTournament E) {T : Finset (Fin k)}
    (hT : IsDirectedTriangle E T) :
    ∃ a : Fin k → Fin n, ∀ p : Fin k → Fin n,
      ambientTriangleActive E T p ↔ ∀ v ∈ T, p v = a v := by
  obtain ⟨a, ha⟩ := triangle_parent_pins hE hT
  have hne (v : Fin k) (hv : v ∈ T) : a v ≠ v := by
    obtain ⟨_, x, y, z, he, hxy, hyz, hzx⟩ := (ha a).mpr (fun _ _ => rfl)
    rw [he] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact fun h => hE.1 _ (h ▸ hzx.2 ▸ hzx.1)
    · exact fun h => hE.1 _ (h ▸ hxy.2 ▸ hxy.1)
    · exact fun h => hE.1 _ (h ▸ hyz.2 ▸ hyz.1)
  refine ⟨fun v => Fin.castLE hkn (a v), fun p => (ha (ambientParent p)).trans ?_⟩
  exact ⟨fun h v hv => (ambientParent_pin hkn p (hne v hv)).mp (h v hv),
    fun h v hv => (ambientParent_pin hkn p (hne v hv)).mpr (h v hv)⟩

private noncomputable def ambientParentMass (k n : ℕ) (_ : Fin k → Fin n) : ℝ :=
  (Fintype.card (Fin k → Fin n) : ℝ)⁻¹

private theorem ambient_triangle_mass {k n : ℕ} (hkn : k ≤ n) [Nonempty (Fin n)]
    {E : Fin k → Fin k → Prop} (hE : IsTournament E) {T : Finset (Fin k)}
    (hT : IsDirectedTriangle E T) :
    finiteEventMass (ambientParentMass k n) (ambientTriangleActive E T) = 1 / (n : ℝ)^3 := by
  obtain ⟨a, ha⟩ := ambient_triangle_pins hkn hE hT
  rw [show ambientTriangleActive (n := n) E T = (fun p => ∀ v ∈ T, p v = a v) from
      funext fun p => propext (ha p)]
  unfold ambientParentMass
  rw [finiteEventMass_parent_pins, hT.1,
    Fintype.card_fin, one_div]

private theorem ambient_triangle_pair_mass_le {k n : ℕ} (hkn : k ≤ n) [Nonempty (Fin n)]
    {E : Fin k → Fin k → Prop} (hE : IsTournament E) {T U : Finset (Fin k)}
    (hT : IsDirectedTriangle E T) (hU : IsDirectedTriangle E U) (hne : T ≠ U) :
    finiteEventMass (ambientParentMass k n)
      (fun p => ambientTriangleActive E T p ∧ ambientTriangleActive E U p) ≤ 1 / (n : ℝ)^6 := by
  classical
  by_cases hd : Disjoint T U
  · obtain ⟨a, ha⟩ := ambient_triangle_pins hkn hE hT
    obtain ⟨b, hb⟩ := ambient_triangle_pins hkn hE hU
    let pin := fun v => if v ∈ T then a v else b v
    have hpin (p : Fin k → Fin n) :
        (ambientTriangleActive E T p ∧ ambientTriangleActive E U p) ↔
        ∀ v ∈ T ∪ U, p v = pin v := by
      rw [ha, hb]
      have hnot (v : Fin k) (hv : v ∈ U) : v ∉ T := fun h => Finset.disjoint_left.mp hd h hv
      constructor
      · rintro ⟨hp, hq⟩ v hv
        rcases Finset.mem_union.mp hv with h | h
        · simpa [pin, h] using hp v h
        · simpa [pin, hnot v h] using hq v h
      · intro hp
        exact ⟨fun v hv => by simpa [pin,hv] using hp v (Finset.mem_union_left U hv),
          fun v hv => by simpa [pin,hnot v hv] using hp v (Finset.mem_union_right T hv)⟩
    rw [show (fun p => ambientTriangleActive E T p ∧ ambientTriangleActive E U p) =
        (fun p => ∀ v ∈ T ∪ U, p v = pin v) from funext fun p => propext (hpin p)]
    unfold ambientParentMass
    rw [finiteEventMass_parent_pins, Finset.card_union_of_disjoint hd,
      hT.1, hU.1, Fintype.card_fin, one_div]
  · have hempty (p : Fin k → Fin n) :
        ¬(ambientTriangleActive E T p ∧ ambientTriangleActive E U p) :=
      fun h => hd (activeTriangles_disjoint (fun _ _ _ hu hu' => hu.2.symm.trans hu'.2) h.1 h.2 hne)
    rw [finiteEventMass]
    simp only [hempty, if_false, Finset.sum_const_zero]
    positivity

private theorem ambient_triangle_union_mass_lower {k n : ℕ}
    [Nonempty (Fin n)] (hkn : k ≤ n)
    {E : Fin k → Fin k → Prop} (hE : IsTournament E) (F : Finset (Finset (Fin k)))
    (hF : F ⊆ directedTriangles E) :
    (F.card : ℝ) / (n : ℝ)^3 - ((F.card : ℝ) * ((F.card : ℝ) - 1) / 2) / (n : ℝ)^6 ≤
      finiteEventMass (ambientParentMass k n) (fun p => ∃ T ∈ F, ambientTriangleActive E T p) := by
  classical
  let w := ambientParentMass k n
  let A := ambientTriangleActive (n := n) E
  have hw (p) : 0 ≤ w p := by unfold w ambientParentMass; positivity
  have hsingle : ∑ i ∈ F, finiteEventMass w (A i) = (F.card : ℝ) / (n : ℝ)^3 := by
    rw [Finset.sum_congr rfl (fun i hi => ambient_triangle_mass hkn hE (mem_directedTriangles.mp (hF hi))),
      Finset.sum_const, nsmul_eq_mul, one_div, ← div_eq_mul_inv]
  have hpair : ∑ ij ∈ F.offDiag, finiteEventMass w (fun p => A ij.1 p ∧ A ij.2 p) ≤
      (F.card : ℝ) * ((F.card : ℝ) - 1) / (n : ℝ)^6 := by
    calc
      _ ≤ ∑ _ij ∈ F.offDiag, (1 / (n : ℝ)^6) := by
        apply Finset.sum_le_sum
        intro ij hij
        obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hij
        exact ambient_triangle_pair_mass_le hkn hE (mem_directedTriangles.mp (hF hi))
          (mem_directedTriangles.mp (hF hj)) hne
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
        rw [Nat.cast_sub (by nlinarith [Nat.le_mul_self F.card]), Nat.cast_mul]
        ring
  have hb := bonferroni_two_lower_bound w hw F A
  rw [hsingle] at hb
  linarith only [hb, hpair, show
    ((F.card : ℝ) * ((F.card : ℝ) - 1) / 2) / (n : ℝ)^6 =
      ((F.card : ℝ) * ((F.card : ℝ) - 1) / (n : ℝ)^6) / 2 by ring]

private theorem ambientParentMass_sum (k n : ℕ) [Nonempty (Fin n)] :
    ∑ p : Fin k → Fin n, ambientParentMass k n p = 1 := by
  have hcard : (Fintype.card (Fin k → Fin n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Fin k → Fin n)
  simp only [ambientParentMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

private theorem ambientAlphaScore_as_mean {k n : ℕ} (κ : ℝ) (E : Fin k → Fin k → Prop) :
    ambientAlphaScore n κ E =
      ∑ p : Fin k → Fin n, ambientParentMass k n p * (1 - κ) ^ activeCycleCount E (ambientParent p) := by
  simp only [ambientAlphaScore, ambientParentMass, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, one_div]

theorem ambientAlphaScore_triangle_bonferroni_bound {k n : ℕ}
    [Nonempty (Fin n)] (hkn : k ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    {E : Fin k → Fin k → Prop} (hE : IsTournament E) (F : Finset (Finset (Fin k)))
    (hF : F ⊆ directedTriangles E) :
    ambientAlphaScore n κ E ≤
      1 - κ * ((F.card : ℝ) / (n : ℝ)^3 -
        ((F.card : ℝ) * ((F.card : ℝ) - 1) / 2) / (n : ℝ)^6) := by
  classical
  let w := ambientParentMass k n
  let A := ambientTriangleActive (n := n) E
  have hw (p) : 0 ≤ w p := by unfold w ambientParentMass; positivity
  have hnorm : ∑ p : Fin k → Fin n, w p = 1 := ambientParentMass_sum k n
  have hscore : ambientAlphaScore n κ E ≤ 1 - κ * finiteEventMass w (fun p => ∃ T ∈ F, A T p) := by
    rw [← hnorm, finiteEventMass, Finset.mul_sum, ← Finset.sum_sub_distrib, ambientAlphaScore_as_mean]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : ∃ T ∈ F, A T p
    · simp only [hp, if_true]
      rw [show w p - κ * w p = w p * (1 - κ) by ring]
      have hcycle : 1 ≤ activeCycleCount E (ambientParent p) := by
        obtain ⟨_, _, h⟩ := hp
        exact activeCycleCount_pos_of_triangle h
      exact mul_le_mul_of_nonneg_left (by
        simpa only [pow_one] using pow_le_pow_of_le_one (sub_nonneg.mpr hκ₁)
          (sub_le_self _ hκ) hcycle) (hw p)
    · simp only [hp, if_false, mul_zero, sub_zero]
      exact mul_le_of_le_one_right (hw p) (pow_le_one₀ (sub_nonneg.mpr hκ₁) (sub_le_self _ hκ))
  exact hscore.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (ambient_triangle_union_mass_lower hkn hE F hF) hκ) 1)

theorem ambientAlphaScore_supercritical_triangle_lower {k n : ℕ} [Nonempty (Fin n)]
    (hkn : k ≤ n) {d : ℝ} (hd : 0 ≤ d) {E : Fin k → Fin k → Prop}
    (hE : IsTournament E) (F : Finset (Finset (Fin k))) (hF : F ⊆ directedTriangles E) :
    1 + d * ((F.card : ℝ) / (n : ℝ)^3 -
      ((F.card : ℝ) * ((F.card : ℝ) - 1) / 2) / (n : ℝ)^6) ≤ ambientAlphaScore n (-d) E := by
  classical
  let w := ambientParentMass k n
  let A := ambientTriangleActive (n := n) E
  have hw (p) : 0 ≤ w p := by unfold w ambientParentMass; positivity
  have hnorm : ∑ p : Fin k → Fin n, w p = 1 := ambientParentMass_sum k n
  have hbase : 1 ≤ 1 + d := by linarith
  refine (add_le_add_left (mul_le_mul_of_nonneg_left
    (ambient_triangle_union_mass_lower hkn hE F hF) hd) 1).trans ?_
  change 1 + d * finiteEventMass w (fun p => ∃ T ∈ F, A T p) ≤ _
  rw [← hnorm, finiteEventMass, Finset.mul_sum, ← Finset.sum_add_distrib,
    ambientAlphaScore_as_mean, sub_neg_eq_add]
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : ∃ T ∈ F, A T p
  · simp only [hp, if_true]
    rw [show w p + d * w p = w p * (1 + d) by ring]
    have hcycle : 1 ≤ activeCycleCount E (ambientParent p) := by
      obtain ⟨_, _, h⟩ := hp
      exact activeCycleCount_pos_of_triangle h
    exact mul_le_mul_of_nonneg_left (by
      simpa only [pow_one] using pow_le_pow_right₀ hbase hcycle) (hw p)
  · simp only [hp, if_false, mul_zero, add_zero]
    exact le_mul_of_one_le_right (hw p) (one_le_pow₀ hbase)

section Supercritical

variable (Γ Ω : Type*) [Group Γ] [Fintype Γ] [Fintype Ω] [DecidableEq Ω]
  [MulAction Γ Ω] [MulAction.IsPretransitive Γ Ω] [Nonempty Ω]

/-- Differentiation of the parent-averaged cycle moment. -/
theorem cycleMoment_hasDerivAt_one {P : Type*} [Fintype P] (mass : P → ℝ)
    (count : P → ℕ) :
    HasDerivAt (fun α => ∑ p : P, mass p * cycleMeasureFactor Γ Ω α ^ count p)
      (burnsideEntropyAmplitude Γ Ω * ∑ p : P, mass p * (count p : ℝ)) 1 := by
  rw [Finset.mul_sum]
  apply HasDerivAt.sum
  intro p _
  convert ((cycleMeasureFactor_hasDerivAt_one Γ Ω).pow (count p)).const_mul (mass p)
    using 1
  rw [cycleMeasureFactor_one Γ Ω]
  simp
  ring

theorem observerAlphaScore_hasDerivAt_one {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (reference : Ω) :
    HasDerivAt (observerAlphaScore E reference Γ)
      (burnsideEntropyAmplitude Γ Ω * expectedActiveCycles E) 1 := by
  have hfun : observerAlphaScore E reference Γ =
      fun α => ∑ p : V → V, (Fintype.card (V → V) : ℝ)⁻¹ *
        cycleMeasureFactor Γ Ω α ^ activeCycleCount E p :=
    funext (observerAlphaScore_eq_parent_cycle_moment E reference)
  rw [hfun]
  exact cycleMoment_hasDerivAt_one Γ Ω (fun _ => (Fintype.card (V → V) : ℝ)⁻¹)
    (activeCycleCount E)

theorem observerAlphaScore_eventually_lt_of_expectedActiveCycles_lt
    {V : Type*} [Fintype V] [DecidableEq V] {E F : V → V → Prop} (reference : Ω)
    (hΩ : 2 ≤ Fintype.card Ω) (hEF : expectedActiveCycles E < expectedActiveCycles F) :
    ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      observerAlphaScore E reference Γ α < observerAlphaScore F reference Γ α := by
  let D := fun α => observerAlphaScore F reference Γ α - observerAlphaScore E reference Γ α
  have hD : D 1 = 0 := by
    simp [D, observerAlphaScore_topology_neutral]
  have hderiv := (observerAlphaScore_hasDerivAt_one Γ Ω F reference).sub
    (observerAlphaScore_hasDerivAt_one Γ Ω E reference)
  have hpos : 0 < burnsideEntropyAmplitude Γ Ω * expectedActiveCycles F -
      burnsideEntropyAmplitude Γ Ω * expectedActiveCycles E :=
    sub_pos.mpr (mul_lt_mul_of_pos_left hEF (burnsideEntropyAmplitude_pos Γ Ω hΩ))
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono _ (show Set.Ioi (1 : ℝ) ⊆ {1}ᶜ from fun _ hx =>
      (Set.mem_Ioi.mp hx).ne'))
  have hsl : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Ioi 1), 0 < slope D 1 α :=
    (tendsto_order.mp hslope).1 0 hpos
  filter_upwards [hsl, self_mem_nhdsWithin] with α hα hright
  simp only [slope_fun_def_field, hD, sub_zero] at hα
  exact sub_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ (sub_pos.mpr hright)).mp hα)

theorem supercritical_modular_score_upper_bound {n m : ℕ} [Nonempty (Fin n)]
    [DecidableEq Γ] {E : Fin n → Fin n → Prop} (hE : ModularTournament E m)
    (reference : Ω) (hΩ : 2 ≤ Fintype.card Ω) {α : ℝ} (hα : 1 < α) :
    observerAlphaScore E reference Γ α ≤
      (1 + (cycleMeasureFactor Γ Ω α - 1) / (n : ℝ)^3)^(n / 3) := by
  rw [observerAlphaScore_modular hE, Fintype.card_fin]
  apply pow_le_pow_right₀
  · have h := cycleMeasureFactor_gt_one_of_gt_one Γ Ω hΩ hα
    linarith [div_nonneg (sub_nonneg.mpr h.le) (show (0 : ℝ) ≤ (n : ℝ)^3 by positivity)]
  · have hm := (modularTournament_scc_depth hE).1
    simp only [Fintype.card_fin] at hm
    omega

theorem supercritical_triangle_score_lower_bound {n : ℕ} [Nonempty (Fin n)]
    {E : Fin n → Fin n → Prop} (hE : IsTournament E) (reference : Ω)
    (hΩ : 2 ≤ Fintype.card Ω) {α : ℝ} (hα : 1 < α) :
    let c : ℝ := (directedTriangles E).card
    1 + (cycleMeasureFactor Γ Ω α - 1) * (c / (n : ℝ)^3 - c^2 / (2 * (n : ℝ)^6)) ≤
      observerAlphaScore E reference Γ α := by
  intro c
  have hd := (cycleMeasureFactor_gt_one_of_gt_one Γ Ω hΩ hα).le
  rw [← ambientAlphaScore_eq_observerAlphaScore, kappaEff,
    show 1 - cycleMeasureFactor Γ Ω α = -(cycleMeasureFactor Γ Ω α - 1) by ring]
  refine le_trans ?_ (ambientAlphaScore_supercritical_triangle_lower le_rfl
    (sub_nonneg.mpr hd) hE (directedTriangles E) (Finset.Subset.refl _))
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hd)
  apply sub_le_sub_left
  have h : c * (c - 1) ≤ c^2 := by
    have hc : 0 ≤ c := by dsimp [c]; positivity
    nlinarith
  rw [show c ^ 2 / (2 * (n : ℝ) ^ 6) = (c ^ 2 / 2) / (n : ℝ) ^ 6 by ring]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right h (by norm_num)) (by positivity)

end Supercritical

end TongWorld.TemporalSelection
