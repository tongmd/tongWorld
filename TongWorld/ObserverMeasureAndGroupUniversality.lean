import TongWorld.ExactCriticalWindow
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Algebra.Group.Action.End
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Observer measures and the finite transitive permutation-rule model. -/

namespace TongWorld.TemporalSelection

open scoped BigOperators
open Filter

section Action

variable (Γ Ω : Type*) [Group Γ] [Fintype Γ] [DecidableEq Γ]
  [Fintype Ω] [DecidableEq Ω] [MulAction Γ Ω]

def fixCount {Γ : Type*} [Group Γ] [MulAction Γ Ω] (g : Γ) : ℕ :=
  (Finset.univ.filter (fun x : Ω => g • x = x)).card

def derangements : Finset Γ :=
  Finset.univ.filter (fun g : Γ => fixCount Ω g = 0)

noncomputable def kappa : ℝ :=
  ((derangements Γ Ω).card : ℝ) / (Fintype.card Γ : ℝ)

omit [Fintype Γ] [DecidableEq Γ] in
private theorem fixCount_one : fixCount Ω (1 : Γ) = Fintype.card Ω := by
  simp [fixCount]

omit [DecidableEq Γ] in
private theorem burnside_nat [MulAction.IsPretransitive Γ Ω] [Nonempty Ω] :
    (∑ g : Γ, fixCount Ω g) = Fintype.card Γ := by
  classical
  letI : ∀ g : Γ, Fintype (MulAction.fixedBy Ω g) := fun _ => Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient Γ Ω) := Fintype.ofFinite _
  letI : Subsingleton (MulAction.orbitRel.Quotient Γ Ω) :=
    (MulAction.pretransitive_iff_subsingleton_quotient Γ Ω).mp inferInstance
  have hcard (g : Γ) : fixCount Ω g = Fintype.card (MulAction.fixedBy Ω g) := by
    rw [fixCount, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp [MulAction.mem_fixedBy]))
  simp_rw [hcard]
  letI : Unique (MulAction.orbitRel.Quotient Γ Ω) :=
    ⟨⟨Quotient.mk'' (Classical.choice ‹Nonempty Ω›)⟩, fun _ => Subsingleton.elim _ _⟩
  simpa using MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (α := Γ) (β := Ω)

omit [DecidableEq Γ] in
theorem burnside_transitive_avg_fixCount [MulAction.IsPretransitive Γ Ω] [Nonempty Ω] :
    (∑ g : Γ, (fixCount Ω g : ℝ)) = (Fintype.card Γ : ℝ) := by
  exact_mod_cast burnside_nat Γ Ω

private def nonderangements : Finset Γ := Finset.univ \ derangements Γ Ω

private theorem card_nonderangements :
    (nonderangements Γ Ω).card = Fintype.card Γ - (derangements Γ Ω).card := by
  simp [nonderangements, Finset.card_sdiff]

private theorem mem_nonderangements (g : Γ) :
    g ∈ nonderangements Γ Ω ↔ fixCount Ω g ≠ 0 := by
  simp [nonderangements, derangements]

theorem jordan_derangement_lower_bound [MulAction.IsPretransitive Γ Ω]
    (hΩ : 2 ≤ Fintype.card Ω) :
    Fintype.card Ω - 1 ≤ (derangements Γ Ω).card := by
  letI : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  let s := nonderangements Γ Ω
  have h1 : (1 : Γ) ∈ s := (mem_nonderangements Γ Ω 1).mpr (by rw [fixCount_one]; omega)
  have hp : (s.erase 1).card ≤ ∑ g ∈ s.erase 1, fixCount Ω g := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun g hg =>
      Nat.one_le_iff_ne_zero.mpr ((mem_nonderangements Γ Ω g).mp (Finset.mem_of_mem_erase hg))
  have htotal : (∑ g ∈ s.erase 1, fixCount Ω g) + Fintype.card Ω ≤ Fintype.card Γ := by
    rw [← fixCount_one Γ Ω, Finset.sum_erase_add _ _ h1, ← burnside_nat Γ Ω]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [Finset.card_erase_of_mem h1, card_nonderangements] at hp
  have hd := Finset.card_le_univ (derangements Γ Ω)
  omega

theorem kappa_pos_lt_one [MulAction.IsPretransitive Γ Ω]
    (hΩ : 2 ≤ Fintype.card Ω) :
    (0 < ((Fintype.card Ω : ℝ) - 1) / (Fintype.card Γ : ℝ) ∧
      ((Fintype.card Ω : ℝ) - 1) / (Fintype.card Γ : ℝ) ≤ kappa Γ Ω) ∧
      kappa Γ Ω < 1 := by
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos (α := Γ)
  have hΩR : (2 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast hΩ
  have hj := jordan_derangement_lower_bound Γ Ω hΩ
  have hjR : (Fintype.card Ω : ℝ) - 1 ≤ (derangements Γ Ω).card := by
    have hc : (Fintype.card Ω : ℝ) ≤ (derangements Γ Ω).card + 1 := by
      exact_mod_cast (show Fintype.card Ω ≤ (derangements Γ Ω).card + 1 by omega)
    linarith
  refine ⟨⟨div_pos (by linarith) hΓ, div_le_div_of_nonneg_right hjR hΓ.le⟩, ?_⟩
  apply (div_lt_one hΓ).mpr
  exact_mod_cast Finset.card_lt_card (show derangements Γ Ω ⊂ Finset.univ from
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
      have hm : (1 : Γ) ∈ derangements Γ Ω := by rw [h]; exact Finset.mem_univ _
      simp [derangements, fixCount_one] at hm
      omega⟩)

noncomputable def cycleMeasureFactor (α : ℝ) : ℝ :=
  (1 / (Fintype.card Γ : ℝ)) *
    ∑ g : Γ, if fixCount Ω g = 0 then 0 else (fixCount Ω g : ℝ) ^ α

theorem cycleMeasureFactor_zero : cycleMeasureFactor Γ Ω 0 = 1 - kappa Γ Ω := by
  classical
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Γ)
  rw [cycleMeasureFactor]
  simp only [Real.rpow_zero]
  have hsum : (∑ g : Γ, if fixCount Ω g = 0 then (0 : ℝ) else 1) =
      ((nonderangements Γ Ω).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    have hs : nonderangements Γ Ω = Finset.univ.filter (fun g : Γ => fixCount Ω g ≠ 0) := by
      ext g
      simp [mem_nonderangements]
    rw [hs, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : fixCount Ω g = 0 <;> simp [derangements, hg]
  rw [hsum, card_nonderangements, Nat.cast_sub (Finset.card_le_univ _), kappa]
  field_simp

omit [DecidableEq Γ] in
theorem cycleMeasureFactor_one [MulAction.IsPretransitive Γ Ω] [Nonempty Ω] :
    cycleMeasureFactor Γ Ω 1 = 1 := by
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Γ)
  rw [cycleMeasureFactor, one_div, ← div_eq_inv_mul, div_eq_one_iff_eq hn, ← burnside_transitive_avg_fixCount Γ Ω]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs with h <;> simp [h]

omit [DecidableEq Γ] in
private theorem cycleMeasureFactor_strictMono (hΩ : 2 ≤ Fintype.card Ω) :
    StrictMono (cycleMeasureFactor Γ Ω) := by
  intro α β hab
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos (α := Γ)
  unfold cycleMeasureFactor
  apply mul_lt_mul_of_pos_left _ (one_div_pos.mpr hΓ)
  apply Finset.sum_lt_sum
  · intro g _
    split_ifs with h
    · rfl
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) hab.le
  · refine ⟨1, Finset.mem_univ _, ?_⟩
    have hΩR : (1 : ℝ) < Fintype.card Ω := by exact_mod_cast (show 1 < Fintype.card Ω by omega)
    change (if fixCount Ω (1 : Γ) = 0 then 0 else (fixCount Ω (1 : Γ) : ℝ) ^ α) <
      (if fixCount Ω (1 : Γ) = 0 then 0 else (fixCount Ω (1 : Γ) : ℝ) ^ β)
    simp only [fixCount_one, show Fintype.card Ω ≠ 0 by omega, if_false]
    exact Real.rpow_lt_rpow_of_exponent_lt hΩR hab

omit [DecidableEq Γ] in
theorem cycleMeasureFactor_lt_one_of_lt_one [MulAction.IsPretransitive Γ Ω]
    (hΩ : 2 ≤ Fintype.card Ω) {α : ℝ} (hα : α < 1) :
    cycleMeasureFactor Γ Ω α < 1 := by
  letI : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  simpa only [cycleMeasureFactor_one Γ Ω] using cycleMeasureFactor_strictMono Γ Ω hΩ hα

omit [DecidableEq Γ] in
theorem cycleMeasureFactor_gt_one_of_gt_one [MulAction.IsPretransitive Γ Ω]
    (hΩ : 2 ≤ Fintype.card Ω) {α : ℝ} (hα : 1 < α) :
    1 < cycleMeasureFactor Γ Ω α := by
  letI : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  simpa only [cycleMeasureFactor_one Γ Ω] using cycleMeasureFactor_strictMono Γ Ω hΩ hα

omit [DecidableEq Γ] in
theorem observer_measure_phase_transition [MulAction.IsPretransitive Γ Ω]
    (hΩ : 2 ≤ Fintype.card Ω) (α : ℝ) :
    (cycleMeasureFactor Γ Ω α < 1 ↔ α < 1) ∧
    (cycleMeasureFactor Γ Ω α = 1 ↔ α = 1) ∧
    (1 < cycleMeasureFactor Γ Ω α ↔ 1 < α) := by
  letI : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have hs := cycleMeasureFactor_strictMono Γ Ω hΩ
  have he := cycleMeasureFactor_one Γ Ω
  exact ⟨by simpa only [he] using (hs.lt_iff_lt (a := α) (b := 1)),
    by simpa only [he] using (hs.injective.eq_iff (a := α) (b := 1)),
    by simpa only [he] using (hs.lt_iff_lt (a := 1) (b := α))⟩

end Action

section Cycles

variable {Γ : Type*} [Group Γ]

/-- Compose labels in action order, starting with the label at vertex zero. -/
def cycleProd {L : ℕ} (g : Fin L → Γ) : Γ := (List.ofFn g).reverse.prod

private def monodromyEquiv (L : ℕ) : (Fin (L+1) → Γ) ≃ Γ × (Fin L → Γ) where
  toFun g := (cycleProd g, fun i => g i.succ)
  invFun p := Fin.cons ((cycleProd p.2)⁻¹ * p.1) p.2
  left_inv g := by
    rw [← Fin.cons_self_tail g]
    simp [cycleProd, List.ofFn_cons, List.reverse_cons, List.prod_append, mul_assoc, Fin.tail]
    exact Fin.cons_self_tail g
  right_inv p := by
    simp [cycleProd, List.ofFn_cons, List.reverse_cons, List.prod_append, mul_assoc]

variable [Fintype Γ]

theorem cycle_monodromy_uniform_in_group (L : ℕ) (h : Γ) [DecidableEq Γ] :
    Fintype.card {g : Fin (L+1) → Γ // cycleProd g = h} = Fintype.card Γ ^ L := by
  classical
  let e := monodromyEquiv (Γ := Γ) L
  let fiber : {g : Fin (L+1) → Γ // cycleProd g = h} ≃ (Fin L → Γ) :=
    (e.subtypeEquiv (q := fun p => p.1 = h) (fun _ => Iff.rfl)).trans
      { toFun := fun p => p.1.2
        invFun := fun t => ⟨(h, t), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hp⟩ => by subst_vars; rfl
        right_inv := fun _ => rfl }
  rw [Fintype.card_congr fiber, Fintype.card_fun, Fintype.card_fin]

theorem group_cycle_frustration_exact [DecidableEq Γ] (Ω : Type*) [Fintype Ω]
    [DecidableEq Ω] [MulAction Γ Ω] (L : ℕ) :
    (Fintype.card {g : Fin (L+1) → Γ // fixCount Ω (cycleProd g) = 0} : ℝ) /
      (Fintype.card (Fin (L+1) → Γ) : ℝ) = kappa Γ Ω := by
  classical
  let e := monodromyEquiv (Γ := Γ) L
  let fiber : {g : Fin (L+1) → Γ // fixCount Ω (cycleProd g) = 0} ≃
      (derangements Γ Ω × (Fin L → Γ)) :=
    (e.subtypeEquiv (q := fun p => fixCount Ω p.1 = 0) (fun _ => Iff.rfl)).trans
      { toFun := fun p => (⟨p.1.1, by simpa [derangements] using p.2⟩, p.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), by exact (Finset.mem_filter.mp p.1.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Fintype.card_congr fiber, Fintype.card_prod, Fintype.card_coe, kappa]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, pow_succ]
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Γ)
  field_simp
  ring

section CycleStates

variable {Ω : Type*} [MulAction Γ Ω]

/-- A state is indexed by its vertex immediately before the corresponding label acts. -/
def IsGroupCycleState {L : ℕ} (g : Fin (L+1) → Γ) (x : Fin (L+1) → Ω) : Prop :=
  x 0 = g (Fin.last L) • x (Fin.last L) ∧
    ∀ i : Fin L, x i.succ = g i.castSucc • x i.castSucc

private def cycleTrace : (L : ℕ) → (Fin (L+1) → Γ) → Ω → Fin (L+1) → Ω
  | 0, _, x => fun _ => x
  | L+1, g, x => Fin.cons x (cycleTrace L (Fin.tail g) (g 0 • x))

omit [Fintype Γ] in
private theorem cycleTrace_zero {L : ℕ} (g : Fin (L+1) → Γ) (x : Ω) :
    cycleTrace L g x 0 = x := by
  cases L <;> simp [cycleTrace]

omit [Fintype Γ] in
private theorem cycleTrace_step {L : ℕ} (g : Fin (L+1) → Γ) (x : Ω) (i : Fin L) :
    cycleTrace L g x i.succ = g i.castSucc • cycleTrace L g x i.castSucc := by
  induction L generalizing x with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [cycleTrace, cycleTrace_zero]
    · have hj : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      simpa [hj, cycleTrace, Fin.tail] using ih (Fin.tail g) (g 0 • x) j

omit [Fintype Γ] in
private theorem cycleTrace_finish {L : ℕ} (g : Fin (L+1) → Γ) (x : Ω) :
    g (Fin.last L) • cycleTrace L g x (Fin.last L) = cycleProd g • x := by
  induction L generalizing x with
  | zero =>
    rw [← Fin.cons_self_tail g]
    simp [cycleProd, List.ofFn_cons, cycleTrace]
  | succ L ih =>
    have hp : cycleProd g = cycleProd (Fin.tail g) * g 0 := by
      conv_lhs => rw [← Fin.cons_self_tail g]
      simp only [cycleProd, List.ofFn_cons, List.reverse_cons, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, Fin.cons_zero]
    rw [hp, mul_smul]
    exact ih (Fin.tail g) (g 0 • x)

private def cycleStateEquiv {L : ℕ} (g : Fin (L+1) → Γ) :
    {x : Fin (L+1) → Ω // IsGroupCycleState g x} ≃ {x : Ω // cycleProd g • x = x} where
  toFun x := ⟨x.1 0, by
    have he : cycleTrace L g (x.1 0) = x.1 := by
      funext i
      induction i using Fin.induction with
      | zero => exact cycleTrace_zero g _
      | succ i ih => rw [cycleTrace_step, ih, x.2.2 i]
    rw [← cycleTrace_finish, he, x.2.1]⟩
  invFun x := ⟨cycleTrace L g x.1, by
    constructor
    · rw [cycleTrace_zero, cycleTrace_finish, x.2]
    · exact cycleTrace_step g x.1⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    induction i using Fin.induction with
    | zero => exact cycleTrace_zero g _
    | succ i ih =>
      change cycleTrace L g (x.1 0) i.succ = x.1 i.succ
      rw [cycleTrace_step]
      exact (congrArg (g i.castSucc • ·) ih).trans (x.2.2 i).symm
  right_inv x := Subtype.ext (cycleTrace_zero g _)

open scoped Classical in
omit [Fintype Γ] in
theorem group_cycle_fixed_point_count [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (g : Fin (L+1) → Γ) :
    (Finset.univ.filter (fun x => IsGroupCycleState (Ω := Ω) g x)).card = fixCount Ω (cycleProd g) := by
  rw [fixCount, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight (by simp)).trans
    ((cycleStateEquiv g).trans (Equiv.subtypeEquivRight (by simp))))

end CycleStates

end Cycles

noncomputable def groupCriticalEpisodes (κ t : ℝ) (n : ℕ) : ℕ :=
  ⌊((n : ℝ)^3 / κ) * (Real.log n + t)⌋₊

noncomputable def groupCriticalTrimerFugacity (κ t : ℝ) (n : ℕ) : ℝ :=
  (1 - κ / (n : ℝ)^3) ^ groupCriticalEpisodes κ t n / 3

private theorem group_fugacity_limit {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * groupCriticalTrimerFugacity κ t n) atTop
      (nhds (Real.exp (-t) / 3)) := by
  let p (n : ℕ) : ℝ := κ / (n : ℝ) ^ 3
  let episode (n : ℕ) : ℝ := groupCriticalEpisodes κ t n
  let error (n : ℕ) : ℝ := Real.log n + episode n * Real.log (1 - p n)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hinv := tendsto_inv_atTop_zero.comp hcast
  have hp : Tendsto p atTop (nhds 0) := by
    have h := (hinv.pow 3).const_mul κ
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero] at h
    apply h.congr
    intro n
    change κ * ((n : ℝ)⁻¹) ^ 3 = κ / (n : ℝ) ^ 3
    simp only [inv_pow, div_eq_mul_inv]
  have hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (nhds 0) := by
    have h := (hinv.pow 2).const_mul κ
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    change κ * ((n : ℝ)⁻¹) ^ 2 = (n : ℝ) * p n
    dsimp [p]
    field_simp
    ring
  have hbound : Tendsto (fun n : ℕ => p n + 2 * ((n : ℝ) * p n + |t| * p n)) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using hp.add ((hnp.add (hp.const_mul |t|)).const_mul 2)
  have hA : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (n : ℝ) + t :=
    (tendsto_atTop_add_const_right _ t (Real.tendsto_log_atTop.comp hcast)).eventually_ge_atTop 0
  have herr : Tendsto error atTop (nhds (-t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hbound
    filter_upwards [hA, eventually_ge_atTop 2] with n hA hn
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    let D : ℝ := (n : ℝ) ^ 3 / κ
    let A : ℝ := Real.log n + t
    have hD : 0 < D := by dsimp [D]; positivity
    have hD2 : 2 ≤ D := by
      dsimp [D]
      rw [le_div_iff₀ hκ]
      have hn3 : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
      linarith
    have hpn : p n = 1 / D := by simp [p, D, one_div_div]
    have hp0 : 0 ≤ p n := by rw [hpn]; positivity
    have hp2 : p n ≤ 1 / 2 := by rw [hpn]; exact one_div_le_one_div_of_le (by norm_num) hD2
    have hle : episode n ≤ D * A := Nat.floor_le (mul_nonneg hD.le hA)
    have hlt : D * A < episode n + 1 := Nat.lt_floor_add_one _
    have hN0 : 0 ≤ episode n := Nat.cast_nonneg _
    have hNp : episode n * p n ≤ A := by
      rw [hpn, mul_one_div, div_le_iff₀ hD, mul_comm A D]
      exact hle
    have hdelta : |A - episode n * p n| ≤ p n := by
      rw [abs_of_nonneg (sub_nonneg.mpr hNp), hpn, le_div_iff₀ hD, sub_mul,
        mul_assoc, one_div_mul_cancel hD.ne', mul_one]
      linarith
    have hlog : |p n + Real.log (1 - p n)| ≤ 2 * (p n)^2 := by
      have hh := Real.abs_log_sub_add_sum_range_le (x := p n)
        (by rw [abs_of_nonneg hp0]; linarith) 1
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_one, Nat.cast_zero,
        div_one, abs_of_nonneg hp0] at hh
      change _ ≤ (p n)^2 / (1 - p n) at hh
      apply hh.trans
      rw [div_le_iff₀ (by linarith : 0 < 1 - p n)]
      nlinarith [mul_nonneg (sq_nonneg (p n)) (show 0 ≤ 1 - 2 * p n by linarith)]
    have hAn : A ≤ (n : ℝ) + |t| := by
      dsimp [A]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith), le_abs_self t]
    rw [Real.norm_eq_abs]
    change |Real.log n + episode n * Real.log (1 - p n) - -t| ≤ _
    rw [show Real.log n + episode n * Real.log (1 - p n) - -t =
      (A - episode n * p n) + episode n * (p n + Real.log (1 - p n)) by dsimp [A]; ring]
    refine (abs_add_le _ _).trans ((add_le_add hdelta
      (show |episode n * (p n + Real.log (1 - p n))| ≤ 2 * (((n : ℝ) + |t|) * p n) from ?_)).trans_eq (by ring))
    rw [abs_mul, abs_of_nonneg hN0]
    calc
      _ ≤ episode n * (2 * (p n)^2) := mul_le_mul_of_nonneg_left hlog hN0
      _ = 2 * ((episode n * p n) * p n) := by ring
      _ ≤ 2 * (((n : ℝ) + |t|) * p n) := by
        gcongr
        exact hNp.trans hAn
  apply ((Real.continuous_exp.continuousAt.tendsto.comp herr).div_const 3).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp2 : p n ≤ 1 / 2 := by
    dsimp [p]
    rw [div_le_iff₀ (by positivity)]
    have hn3 : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
    linarith
  change Real.exp (Real.log n + (groupCriticalEpisodes κ t n : ℝ) * Real.log (1 - p n)) / 3 = _
  rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < n by linarith),
    ← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]
  unfold groupCriticalTrimerFugacity p
  ring

theorem group_critical_fugacity_and_poisson_limit {Γ Ω : Type*} [Group Γ]
    [Fintype Γ] [DecidableEq Γ] [Fintype Ω] [DecidableEq Ω] [MulAction Γ Ω]
    [MulAction.IsPretransitive Γ Ω] (hΩ : 2 ≤ Fintype.card Ω) (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * groupCriticalTrimerFugacity (kappa Γ Ω) t n)
      atTop (nhds (Real.exp (-t) / 3)) ∧
    Tendsto (fun n : ℕ => hardTrimerZ (groupCriticalTrimerFugacity (kappa Γ Ω) t n) n)
      atTop (nhds (Real.exp (Real.exp (-t) / 3))) := by
  obtain ⟨⟨hp, hl⟩, hu⟩ := kappa_pos_lt_one Γ Ω hΩ
  have hk := hp.trans_le hl
  have h := group_fugacity_limit hk hu.le t
  refine ⟨h, hardTrimerZ_poisson_limit (fun n => ?_) h⟩
  unfold groupCriticalTrimerFugacity
  have hp : kappa Γ Ω / (n : ℝ) ^ 3 ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact div_le_one_of_le₀ (hu.le.trans (one_le_pow₀ hnR)) (by positivity)
  exact div_nonneg (pow_nonneg (sub_nonneg.mpr hp) _) (by norm_num)

section Examples

private theorem zmod_fixCount {q : ℕ} [NeZero q] (g : Multiplicative (ZMod q)) :
    fixCount (ZMod q) g = if g = 1 then q else 0 := by
  by_cases hg : g = 1
  · simp [hg, fixCount_one, ZMod.card]
  · have hn (x : ZMod q) : ¬g • x = x := by
      change ¬g.toAdd + x = x
      intro h
      apply hg
      exact (add_right_cancel (h.trans (zero_add x).symm) : g.toAdd = 0)
    rw [if_neg hg, fixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ => hn x

theorem kappa_zmod (q : ℕ) [NeZero q] :
    kappa (Multiplicative (ZMod q)) (ZMod q) = 1 - 1 / (q : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hd : derangements (Multiplicative (ZMod q)) (ZMod q) = Finset.univ.erase 1 := by
    ext g
    simp [derangements, zmod_fixCount, NeZero.ne q]
  rw [kappa, hd, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [Fintype.card_multiplicative, ZMod.card, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)), Nat.cast_one]
  field_simp

theorem zmod_cycleMeasureFactor_closed_form (q : ℕ) [NeZero q] (α : ℝ) :
    cycleMeasureFactor (Multiplicative (ZMod q)) (ZMod q) α = (q : ℝ) ^ (α - 1) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold cycleMeasureFactor
  have hs : (∑ g : Multiplicative (ZMod q),
      if fixCount (ZMod q) g = 0 then (0 : ℝ) else (fixCount (ZMod q) g : ℝ) ^ α) =
      (q : ℝ) ^ α := by
    simp_rw [zmod_fixCount]
    rw [Finset.sum_eq_single (1 : Multiplicative (ZMod q))]
    · simp [NeZero.ne q]
    · intro g _ hg
      simp [hg]
    · simp
  rw [hs]
  rw [Fintype.card_multiplicative, ZMod.card, Real.rpow_sub hq, Real.rpow_one]
  ring

private theorem kappa_sym_fin (q : ℕ) :
    kappa (Equiv.Perm (Fin q)) (Fin q) = (numDerangements q : ℝ) / q.factorial := by
  have he : (derangements (Equiv.Perm (Fin q)) (Fin q)).card =
      Fintype.card (_root_.derangements (Fin q)) := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro g
    simp [derangements, fixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      _root_.derangements, Equiv.Perm.smul_def]
  rw [kappa, he, card_derangements_eq_numDerangements, Fintype.card_perm, Fintype.card_fin]

theorem kappa_sym_four : kappa (Equiv.Perm (Fin 4)) (Fin 4) = 3 / 8 := by
  rw [kappa_sym_fin]
  norm_num [numDerangements, Nat.factorial]

theorem kappa_sym_two : kappa (Equiv.Perm (Fin 2)) (Fin 2) = 1 / 2 := by
  rw [kappa_sym_fin]
  norm_num [numDerangements, Nat.factorial]

end Examples

noncomputable def groupCriticalThreshold (κ : ℝ) (n m : ℕ) : ℝ :=
  1 - (1 - κ / (n : ℝ)^3) ^ m

theorem group_parameter_free_invariant (κ : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ)^3 * groupCriticalThreshold κ n 1 = κ := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [groupCriticalThreshold, pow_one, sub_sub_cancel]
  field_simp

section Graph

variable {V Γ Ω : Type*} [Fintype V] [DecidableEq V] [Group Γ]
  [Fintype Γ] [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [MulAction Γ Ω]

abbrev LocalGroupTrial (V Γ : Type*) := V → V × Γ

noncomputable def trialGroupMass (_ : LocalGroupTrial V Γ) : ℝ :=
  (Fintype.card (LocalGroupTrial V Γ) : ℝ)⁻¹

private theorem localTrial_card_pos : 0 < Fintype.card (LocalGroupTrial V Γ) := by
  classical
  exact Fintype.card_pos_iff.mpr ⟨fun v => (v, 1)⟩

private theorem trialGroupMass_sum : (∑ x : LocalGroupTrial V Γ, trialGroupMass x) = 1 := by
  classical
  have h : (Fintype.card (LocalGroupTrial V Γ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (localTrial_card_pos (V := V) (Γ := Γ)).ne'
  simp [trialGroupMass, h]

/-- An unsupported parent produces a constant from the same sampled group label. -/
noncomputable def groupLocalValue (E : V → V → Prop) (reference : Ω)
    (v : V) (choice : V × Γ) (state : V → Ω) : Ω := by
  classical
  exact choice.2 • (if E choice.1 v then state choice.1 else reference)

noncomputable def numFixedPoints (E : V → V → Prop) (reference : Ω)
    (x : LocalGroupTrial V Γ) : ℕ := by
  classical
  exact (Finset.univ.filter fun state : V → Ω =>
    IsFixedPointGen (fun v => groupLocalValue E reference v (x v)) state).card

noncomputable def observerAlphaScore (E : V → V → Prop) (reference : Ω) (Γ : Type*)
    [Group Γ] [Fintype Γ] [MulAction Γ Ω] (α : ℝ) : ℝ :=
  ∑ x : LocalGroupTrial V Γ, trialGroupMass x *
    if numFixedPoints E reference x = 0 then 0 else (numFixedPoints E reference x : ℝ) ^ α

noncomputable def groupOperationalSuccess (E : V → V → Prop) (reference : Ω)
    (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ Ω] : ℝ :=
  observerAlphaScore E reference Γ 0

omit [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] in
private theorem groupLocalValue_respects (E : V → V → Prop) (reference : Ω)
    (x : LocalGroupTrial V Γ) :
    RespectsGraphGen E (fun v => groupLocalValue E reference v (x v)) := by
  classical
  intro v a b hab
  by_cases hv : E (x v).1 v
  · simp only [groupLocalValue, hv, if_true, hab _ hv]
  · simp [groupLocalValue, hv]

omit [DecidableEq Ω] in
theorem observerAlphaScore_dag {E : V → V → Prop} (h : DAG E) (reference : Ω) (α : ℝ) :
    observerAlphaScore E reference Γ α = 1 := by
  classical
  have hnum (x : LocalGroupTrial V Γ) : numFixedPoints E reference x = 1 := by
    obtain ⟨a, ha, hu⟩ := dag_unique_fixed_point_gen h (groupLocalValue_respects E reference x)
    unfold numFixedPoints
    rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu b, fun hb => hb.symm ▸ ha⟩
  simp only [observerAlphaScore, hnum, one_ne_zero, if_false, Nat.cast_one, Real.one_rpow, mul_one]
  exact trialGroupMass_sum

omit [Fintype V] [DecidableEq V] [Nonempty Ω] in
private theorem group_label_uniform [MulAction.IsPretransitive Γ Ω] (a b : Ω) :
    (∑ g : Γ, if g • a = b then (1 : ℝ) else 0) = Fintype.card Γ / (Fintype.card Ω : ℝ) := by
  classical
  let count (x : Ω) := ∑ g : Γ, if g • a = x then (1 : ℝ) else 0
  have hc (x : Ω) : count b = count x := by
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq Γ b x
    unfold count
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    change (if g • a = b then (1 : ℝ) else 0) = if (h * g) • a = x then 1 else 0
    rw [← hh, mul_smul]
    simp
  have ht : (Fintype.card Ω : ℝ) * count b = Fintype.card Γ := by
    calc
      _ = ∑ _ : Ω, count b := by simp [mul_comm]
      _ = ∑ x : Ω, count x := Finset.sum_congr rfl fun x _ => hc x
      _ = _ := by
        unfold count
        rw [Finset.sum_comm]
        simp
  have hp : (0 : ℝ) < Fintype.card Ω := by
    letI : Nonempty Ω := ⟨a⟩
    exact_mod_cast Fintype.card_pos (α := Ω)
  apply (eq_div_iff hp.ne').mpr
  simpa [count, mul_comm] using ht

omit [Nonempty Ω] in
theorem observerAlphaScore_topology_neutral [MulAction.IsPretransitive Γ Ω]
    (E : V → V → Prop) (reference : Ω) :
    observerAlphaScore E reference Γ 1 = 1 := by
  classical
  let indicator (a : V → Ω) (v : V) (c : V × Γ) : ℝ :=
    if groupLocalValue E reference v c a = a v then 1 else 0
  have hnum (x : LocalGroupTrial V Γ) :
      (numFixedPoints E reference x : ℝ) =
        ∑ a : V → Ω, ∏ v : V, indicator a v (x v) := by
    rw [numFixedPoints, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : IsFixedPointGen (fun v => groupLocalValue E reference v (x v)) a
    · simp [ha, indicator, fun v => (ha v).symm]
    · have hv : ∃ v, groupLocalValue E reference v (x v) a ≠ a v := by
        simpa [IsFixedPointGen, eq_comm] using ha
      obtain ⟨v, hv⟩ := hv
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [indicator, hv])]
      simp [ha]
  have hlocal (a : V → Ω) (v : V) :
      (∑ c : V × Γ, indicator a v c) =
        (Fintype.card V : ℝ) * (Fintype.card Γ / (Fintype.card Ω : ℝ)) := by
    rw [Fintype.sum_prod_type]
    simp only [indicator, groupLocalValue]
    simp_rw [group_label_uniform]
    simp [mul_comm]
  have hre (x : LocalGroupTrial V Γ) :
      (if numFixedPoints E reference x = 0 then 0 else (numFixedPoints E reference x : ℝ) ^ (1 : ℝ)) =
        (numFixedPoints E reference x : ℝ) := by
    split_ifs with h <;> simp [h]
  unfold observerAlphaScore
  simp only [hre]
  simp only [hnum, trialGroupMass, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Fintype.prod_sum, hlocal, Finset.prod_const, Finset.card_univ,
    Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod, Nat.cast_pow, Nat.cast_mul]
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by
    letI : Nonempty Ω := ⟨reference⟩
    exact_mod_cast Fintype.card_ne_zero (α := Ω)
  have htrial : (((Fintype.card V : ℝ) * Fintype.card Γ) ^ Fintype.card V) ≠ 0 := by
    have h := (localTrial_card_pos (V := V) (Γ := Γ)).ne'
    rw [Fintype.card_fun, Fintype.card_prod] at h
    exact_mod_cast h
  rw [← mul_div_assoc, div_pow]
  field_simp

def activeGroupEdge (E : V → V → Prop) (x : LocalGroupTrial V Γ) (u v : V) : Prop :=
  E u v ∧ (x v).1 = u

open scoped Classical in
private noncomputable def groupFixedPointRestriction (E : V → V → Prop)
    (reference : Ω) (x : LocalGroupTrial V Γ) (S : Finset V)
    (hcut : IsFeedbackVertexSet (activeGroupEdge E x) S)
    (hclosed : ∀ u v, activeGroupEdge E x u v → v ∈ S → u ∈ S) :
    {a : V → Ω // IsFixedPointGen (fun v => groupLocalValue E reference v (x v)) a} ≃
      {a : S → Ω // ∀ v : S, a v =
        (x v).2 • (if h : E (x v).1 v ∧ (x v).1 ∈ S then a ⟨(x v).1, h.2⟩ else reference)} := by
  classical
  -- Closing the cut requires all retained inputs to lie inside the boundary.
  let F (v : V) := groupLocalValue E reference v (x v)
  let clamp (b : S → Ω) (v : V) (a : V → Ω) :=
    if hv : v ∈ S then b ⟨v, hv⟩ else F v a
  have hres (b : S → Ω) : RespectsGraphGen
      (fun u v => activeGroupEdge E x u v ∧ v ∉ S) (clamp b) := by
    intro v a a' he
    by_cases hv : v ∈ S
    · simp [clamp, hv]
    · by_cases ha : E (x v).1 v
      · have hh := he (x v).1 ⟨⟨ha, rfl⟩, hv⟩
        simp [clamp, hv, F, groupLocalValue, ha, hh]
      · simp [clamp, hv, F, groupLocalValue, ha]
  let extend (b : S → Ω) := (dag_unique_fixed_point_gen hcut (hres b)).exists.choose
  have hextend (b : S → Ω) := (dag_unique_fixed_point_gen hcut (hres b)).exists.choose_spec
  have hrestrict (b : S → Ω) (v : S) : extend b v = b v := by
    simpa [extend, clamp, v.property] using hextend b v
  have hin (v : S) (hp : E (x v).1 v) : (x v).1 ∈ S :=
    hclosed _ _ ⟨hp, rfl⟩ v.property
  refine
    { toFun := fun a => ⟨fun v => a.1 v, ?_⟩
      invFun := fun b => ⟨extend b.1, ?_⟩
      left_inv := ?_
      right_inv := fun b => Subtype.ext (funext (hrestrict b.1)) }
  · intro v
    by_cases hp : E (x v).1 v
    · simpa [groupLocalValue, hp, hin v hp] using a.2 v
    · simpa [groupLocalValue, hp] using a.2 v
  · intro v
    by_cases hv : v ∈ S
    · let w : S := ⟨v, hv⟩
      have h := b.2 w
      by_cases hp : E (x v).1 v
      · have hu := hin w hp
        rw [show v = w.val from rfl, hrestrict b.1 w]
        change b.1 w = groupLocalValue E reference w (x w) (extend b.1)
        rw [groupLocalValue, if_pos hp, hrestrict b.1 ⟨(x v).1, hu⟩]
        exact h.trans (by rw [dif_pos ⟨hp, hu⟩])
      · rw [show v = w.val from rfl, hrestrict b.1 w]
        change b.1 w = groupLocalValue E reference w (x w) (extend b.1)
        rw [groupLocalValue, if_neg hp]
        exact h.trans (by rw [dif_neg (fun he => hp he.1)])
    · simpa [clamp, hv] using hextend b.1 v
  · intro a
    apply Subtype.ext
    apply (dag_unique_fixed_point_gen hcut (hres (fun v => a.1 v))).unique
    · exact hextend _
    · intro v
      by_cases hv : v ∈ S
      · simp [clamp, hv]
      · simpa [clamp, hv] using a.2 v

/-- Labels along the edges of an indexed cycle, with the closing edge last. -/
def groupCycleLabels {I : Type*} {L : I → ℕ} (x : LocalGroupTrial V Γ)
    (vertices : (Σ i, Fin (L i + 1)) ↪ V) (i : I) (j : Fin (L i + 1)) : Γ :=
  (x (vertices ⟨i, finRotate (L i+1) j⟩)).2

omit [Fintype Γ] in
/-- A disjoint active-cycle cover whose removal leaves a DAG accounts for every solution. -/
theorem numFixedPoints_eq_cycle_product {I : Type*} [Fintype I] {L : I → ℕ}
    (E : V → V → Prop) (reference : Ω) (x : LocalGroupTrial V Γ)
    (vertices : (Σ i, Fin (L i + 1)) ↪ V)
    (hcut : IsFeedbackVertexSet (activeGroupEdge E x) (Finset.univ.map vertices))
    (hwrap : ∀ i, activeGroupEdge E x (vertices ⟨i, Fin.last (L i)⟩) (vertices ⟨i, 0⟩))
    (hstep : ∀ i (j : Fin (L i)), activeGroupEdge E x (vertices ⟨i, j.castSucc⟩)
      (vertices ⟨i, j.succ⟩)) :
    numFixedPoints E reference x =
      ∏ i : I, fixCount Ω (cycleProd (groupCycleLabels x vertices i)) := by
  classical
  let S : Finset V := Finset.univ.map vertices
  have hmem (k : Σ i, Fin (L i+1)) : vertices k ∈ S := Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
  let e : (Σ i, Fin (L i+1)) ≃ S :=
    Equiv.ofBijective (fun k => ⟨vertices k, hmem k⟩)
      ⟨fun _ _ h => vertices.injective (congrArg Subtype.val h), fun v => by
        obtain ⟨k, _, h⟩ := Finset.mem_map.mp v.property
        exact ⟨k, Subtype.ext h⟩⟩
  have edge_unique {u u' v : V} (h : activeGroupEdge E x u v) (h' : activeGroupEdge E x u' v) :
      u = u' := h.2.symm.trans h'.2
  have hclosed (u v : V) (he : activeGroupEdge E x u v) (hv : v ∈ S) : u ∈ S := by
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_map.mp hv
    cases j using Fin.cases with
    | zero =>
      rw [edge_unique he (hwrap i)]
      exact hmem _
    | succ k =>
      rw [edge_unique he (hstep i k)]
      exact hmem _
  let restrict := groupFixedPointRestriction E reference x S hcut hclosed
  let P (a : S → Ω) := ∀ v : S, a v =
    (x v).2 • (if h : E (x v).1 v ∧ (x v).1 ∈ S then a ⟨(x v).1, h.2⟩ else reference)
  let Q (a : ∀ i, Fin (L i+1) → Ω) := ∀ i, IsGroupCycleState (groupCycleLabels x vertices i) (a i)
  let states : (S → Ω) ≃ (∀ i, Fin (L i+1) → Ω) :=
    { toFun := fun a i j => a (e ⟨i, j⟩)
      invFun := fun a v => a (e.symm v).1 (e.symm v).2
      left_inv := fun a => funext fun v => congrArg a (e.apply_symm_apply v)
      right_inv := by
        intro b
        funext i j
        exact congrArg (fun k : Σ i, Fin (L i+1) => b k.1 k.2) (e.symm_apply_apply ⟨i, j⟩) }
  have local_value (a : S → Ω) (u v : Σ i, Fin (L i+1))
      (he : activeGroupEdge E x (vertices u) (vertices v)) :
      ((x (e v)).2 • (if h : E (x (e v)).1 (e v) ∧ (x (e v)).1 ∈ S
        then a ⟨(x (e v)).1, h.2⟩ else reference)) = (x (vertices v)).2 • a (e u) := by
    change E _ _ ∧ _ at he
    have hp : E (x (e v)).1 (e v) ∧ (x (e v)).1 ∈ S := by
      change E (x (vertices v)).1 (vertices v) ∧ (x (vertices v)).1 ∈ S
      rw [he.2]
      exact ⟨he.1, hmem u⟩
    rw [dif_pos hp]
    exact congrArg ((x (vertices v)).2 • ·) (congrArg a (Subtype.ext he.2))
  have hpq (a : S → Ω) : P a ↔ Q (states a) := by
    constructor
    · intro ha i
      refine ⟨?_, fun j => ?_⟩
      · rw [show groupCycleLabels x vertices i (Fin.last (L i)) = (x (vertices ⟨i, 0⟩)).2 by
          simp [groupCycleLabels, finRotate_last]]
        exact (ha (e ⟨i, 0⟩)).trans (local_value a _ _ (hwrap i))
      · rw [show groupCycleLabels x vertices i j.castSucc = (x (vertices ⟨i, j.succ⟩)).2 by
          unfold groupCycleLabels
          rw [show finRotate (L i+1) j.castSucc = j.succ from finRotate_of_lt j.isLt]]
        exact (ha (e ⟨i, j.succ⟩)).trans (local_value a _ _ (hstep i j))
    · intro ha v
      obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective v
      refine Fin.cases ?_ (fun k => ?_) j
      · rw [local_value a _ _ (hwrap i)]
        simpa [groupCycleLabels, finRotate_last, states] using (ha i).1
      · rw [local_value a _ _ (hstep i k)]
        simpa [groupCycleLabels, states,
          show finRotate (L i+1) k.castSucc = k.succ from finRotate_of_lt k.isLt] using (ha i).2 k
  let allCycles : {a // Q a} ≃ (∀ i, {a : Fin (L i+1) → Ω //
      IsGroupCycleState (groupCycleLabels x vertices i) a}) :=
    { toFun := fun a i => ⟨a.1 i, a.2 i⟩
      invFun := fun a => ⟨fun i => (a i).1, fun i => (a i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold numFixedPoints
  rw [← Fintype.card_coe]
  let unfilter : {a : V → Ω // a ∈ Finset.univ.filter
      (IsFixedPointGen (fun v => groupLocalValue E reference v (x v)))} ≃
      {a : V → Ω // IsFixedPointGen (fun v => groupLocalValue E reference v (x v)) a} :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  let chain := unfilter.trans (restrict.trans ((states.subtypeEquiv hpq).trans allCycles))
  rw [Fintype.card_congr chain, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_congr (cycleStateEquiv (Ω := Ω) (groupCycleLabels x vertices i)), fixCount,
    ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))

omit [Fintype V] [DecidableEq V] in
private theorem indexed_cycle_of_not_dag {R : V → V → Prop} (hn : ¬ DAG R) :
    ∃ (L : ℕ) (c : Fin (L+1) ↪ V), R (c (Fin.last L)) (c 0) ∧
      ∀ i : Fin L, R (c i.castSucc) (c i.succ) := by
  classical
  by_cases hirr : ∀ v, ¬ R v v
  · have hflip : ¬ DAG (flip R) := fun h => hn fun v hv => h v hv.swap
    obtain ⟨a, l, hn, _, h⟩ := simpleDirectedCycle_of_not_dag (flip R) hirr hflip
    let v (j : Fin (l.length+1)) := (a :: l).get j
    let c : Fin (l.length+1) ↪ V := ⟨v, List.nodup_iff_injective_get.mp hn⟩
    have hc : List.Chain' R ((a :: l) ++ [a]) := h
    refine ⟨l.length, c, ?_, fun j => ?_⟩
    · have h := List.chain'_iff_get.mp hc l.length (by simp)
      change R (a :: l ++ [a])[l.length] (a :: l ++ [a])[l.length+1] at h
      rw [List.getElem_append_left (by simp : l.length < (a :: l).length),
        List.getElem_append_right (by simp : (a :: l).length ≤ l.length+1)] at h
      simpa [c, v, List.get_eq_getElem, Fin.last] using h
    · have h := List.chain'_iff_get.mp hc j.val (by simp; omega)
      change R (a :: l ++ [a])[j.val] (a :: l ++ [a])[j.val+1] at h
      rw [List.getElem_append_left (by simp; omega : j.val < (a :: l).length),
        List.getElem_append_left (by simp : j.val+1 < (a :: l).length)] at h
      exact h
  · push_neg at hirr
    obtain ⟨v, hv⟩ := hirr
    exact ⟨0, ⟨fun _ => v, fun a b _ => Fin.ext (by omega)⟩, hv, fun i => i.elim0⟩

private structure ActiveCycleCover (R : V → V → Prop) (excluded : Finset V) where
  Index : Type
  finiteIndex : Fintype Index
  length : Index → ℕ
  vertices : (Σ i, Fin (length i+1)) ↪ V
  outside : ∀ k, vertices k ∉ excluded
  wrap : ∀ i, R (vertices ⟨i, Fin.last (length i)⟩) (vertices ⟨i, 0⟩)
  step : ∀ i (j : Fin (length i)), R (vertices ⟨i, j.castSucc⟩) (vertices ⟨i, j.succ⟩)
  dag : DAG (fun u v => R u v ∧ v ∉ excluded ∧ v ∉ Set.range vertices)

private theorem activeCycleCover_exists (R : V → V → Prop) (S : Finset V) :
    Nonempty (ActiveCycleCover R S) := by
  classical
  suffices h : ∀ n : ℕ, ∀ S : Finset V, Sᶜ.card = n → Nonempty (ActiveCycleCover R S) from
    h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn
    by_cases hd : DAG (fun u v => R u v ∧ v ∉ S)
    · refine ⟨⟨Empty, inferInstance, Empty.elim, ⟨fun k => k.1.elim, fun k => k.1.elim⟩,
        (fun k => k.1.elim), (fun i => i.elim), (fun i _ => i.elim), ?_⟩⟩
      exact fun v hv => hd v (hv.mono fun _ _ he => ⟨he.1, he.2.1⟩)
    · obtain ⟨L, c, hc, hs⟩ := indexed_cycle_of_not_dag hd
      let C : Finset V := Finset.univ.map c
      have hout (j : Fin (L+1)) : c j ∉ S := Fin.cases hc.2 (fun k => (hs k).2) j
      have hlt : (S ∪ C)ᶜ.card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.compl_subset_compl.mpr
          (Finset.subset_union_left : S ⊆ S ∪ C), ?_⟩
        intro he
        have hmem : c 0 ∈ (S ∪ C)ᶜ := by rw [he]; simpa using hout 0
        exact (Finset.mem_compl.mp hmem) (Finset.mem_union_right S (Finset.mem_map.mpr
          ⟨0, Finset.mem_univ _, rfl⟩))
      obtain ⟨tail⟩ := ih _ hlt (S ∪ C) rfl
      letI : Fintype tail.Index := tail.finiteIndex
      let len : Unit ⊕ tail.Index → ℕ := Sum.elim (fun _ => L) tail.length
      let b (k : Σ i, Fin (len i+1)) : V :=
        match k with
        | ⟨.inl _, j⟩ => c j
        | ⟨.inr i, j⟩ => tail.vertices ⟨i, j⟩
      have hsep (j : Fin (L+1)) (k : Σ i, Fin (tail.length i+1)) :
          c j ≠ tail.vertices k := fun hh =>
        tail.outside k (Finset.mem_union_right S (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hh⟩))
      have hb : Function.Injective b := by
        rintro ⟨i,j⟩ ⟨k,l⟩ he
        cases i with
        | inl i =>
          cases k with
          | inl k =>
            cases i
            cases k
            exact congrArg (Sigma.mk (Sum.inl ())) (c.injective he)
          | inr k => exact (hsep j ⟨k,l⟩ he).elim
        | inr i =>
          cases k with
          | inl k => exact (hsep l ⟨i,j⟩ he.symm).elim
          | inr k =>
            exact congrArg (fun p : Σ i, Fin (tail.length i+1) => (⟨Sum.inr p.1,p.2⟩ :
              Σ i, Fin (len i+1))) (tail.vertices.injective he)
      refine ⟨⟨Unit ⊕ tail.Index, inferInstance, len, ⟨b,hb⟩, ?_, ?_, ?_, ?_⟩⟩
      · rintro ⟨i,j⟩
        cases i with
        | inl i => exact hout j
        | inr i => exact fun h => tail.outside ⟨i,j⟩ (Finset.mem_union_left C h)
      · intro i
        cases i with
        | inl i => exact hc.1
        | inr i => exact tail.wrap i
      · intro i j
        cases i with
        | inl i => exact (hs j).1
        | inr i => exact tail.step i j
      · intro v hv
        apply tail.dag v
        apply hv.mono
        intro u w h
        refine ⟨h.1, ?_, fun ⟨k,hk⟩ => h.2.2 ⟨⟨Sum.inr k.1,k.2⟩,hk⟩⟩
        intro hw
        rcases Finset.mem_union.mp hw with hw | hw
        · exact h.2.1 hw
        · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hw
          exact h.2.2 ⟨⟨Sum.inl (),j⟩,hj⟩

omit [Fintype Γ] in
theorem group_active_cycle_count (E : V → V → Prop) (reference : Ω) (x : LocalGroupTrial V Γ) :
    ∃ (I : Type) (hI : Fintype I) (L : I → ℕ) (b : (Σ i, Fin (L i+1)) ↪ V),
      letI := hI
      (∀ i, activeGroupEdge E x (b ⟨i, Fin.last (L i)⟩) (b ⟨i, 0⟩)) ∧
      (∀ i (j : Fin (L i)), activeGroupEdge E x (b ⟨i,j.castSucc⟩) (b ⟨i,j.succ⟩)) ∧
      IsFeedbackVertexSet (activeGroupEdge E x) (Finset.univ.map b) ∧
      numFixedPoints E reference x = ∏ i, fixCount Ω (cycleProd (groupCycleLabels x b i)) := by
  classical
  obtain ⟨cover⟩ := activeCycleCover_exists (activeGroupEdge E x) ∅
  letI := cover.finiteIndex
  have hcut : IsFeedbackVertexSet (activeGroupEdge E x) (Finset.univ.map cover.vertices) := by
    intro v hv
    apply cover.dag v
    apply hv.mono
    intro u w h
    exact ⟨h.1, Finset.not_mem_empty _, fun ⟨k,hk⟩ => h.2
      (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hk⟩)⟩
  exact ⟨cover.Index, cover.finiteIndex, cover.length, cover.vertices, cover.wrap, cover.step, hcut,
    numFixedPoints_eq_cycle_product E reference x cover.vertices hcut cover.wrap cover.step⟩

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
  let e := monodromyEquiv (Γ := Γ) L
  have he := e.sum_comp (fun p => fixedPointMoment α (fixCount Ω p.1))
  change (∑ g : Fin (L+1) → Γ, fixedPointMoment α (fixCount Ω (cycleProd g))) = _ at he
  rw [he, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_mul, ← Finset.mul_sum,
    cycleMeasureFactor, one_div, fixedPointMoment]
  have hΓ : (Fintype.card (Fin L → Γ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Fin L → Γ)
  field_simp
  ring

private theorem graph_alpha_measure_given_cover {I : Type*} [Fintype I] {L : I → ℕ}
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

/-- Given the parents, averaging over independent labels gives one factor per active cycle. -/
theorem graph_alpha_measure_given_parents (E : V → V → Prop) (reference : Ω)
    (parent : V → V) (α : ℝ) :
    ∃ c : ℕ, (Fintype.card (V → Γ) : ℝ)⁻¹ *
      (∑ g : V → Γ, if numFixedPoints E reference (fun v => (parent v, g v)) = 0 then 0
        else (numFixedPoints E reference (fun v => (parent v, g v)) : ℝ) ^ α) =
        cycleMeasureFactor Γ Ω α ^ c := by
  obtain ⟨I, hI, _, b, hw, hs, hcut, _⟩ :=
    group_active_cycle_count E reference (fun v => (parent v, (1 : Γ)))
  letI := hI
  exact ⟨Fintype.card I, graph_alpha_measure_given_cover E reference parent α b hcut hw hs⟩

end Graph

section Modular

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem triangle_mono {R E : V → V → Prop} {T : Finset V}
    (hR : ∀ u v, R u v → E u v) (hT : IsDirectedTriangle R T) : IsDirectedTriangle E T := by
  obtain ⟨hc, a,b,c,rfl,hab,hbc,hca⟩ := hT
  exact ⟨hc,a,b,c,rfl,hR _ _ hab,hR _ _ hbc,hR _ _ hca⟩

private theorem cycle_in_modular_is_triangle {R E : V → V → Prop} {m L : ℕ}
    (hmod : ModularTournament E m) (hR : ∀ u v, R u v → E u v) (c : Fin (L+1) ↪ V)
    (hw : R (c (Fin.last L)) (c 0)) (hs : ∀ j : Fin L, R (c j.castSucc) (c j.succ)) :
    IsDirectedTriangle R (Finset.univ.map c) := by
  have hc (j : Fin (L+1)) : Reaches E (c 0) (c j) := by
    induction j using Fin.induction with
    | zero => exact .refl
    | succ j ih => exact ih.tail (hR _ _ (hs j))
  have hr (j : Fin (L+1)) : Reaches E (c j) (c (Fin.last L)) := by
    induction j using Fin.reverseInduction with
    | last => exact .refl
    | cast j ih => exact (Relation.ReflTransGen.single (hR _ _ (hs j))).trans ih
  have hsub : Finset.univ.map c ⊆ sccVertices E (c 0) := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    exact mem_sccVertices.mpr ⟨hc j, (hr j).tail (hR _ _ hw)⟩
  have hL := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hL
  have hb : L ≤ 2 := by
    rcases modularTournament_no_giant_scc hmod (c 0) with h | ⟨h,_⟩ <;> omega
  interval_cases L
  · exact (hmod.1.1 _ (hR _ _ hw)).elim
  · exact (hmod.1.2.1 _ _ (hR _ _ (hs 0)) (hR _ _ hw)).elim
  · refine ⟨by simp, c 0, c 1, c 2, ?_, hs 0, hs 1, hw⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩

private theorem cycle_cover_triangle_card {I : Type*} [Fintype I] {L : I → ℕ}
    {R E : V → V → Prop} {m : ℕ} (hmod : ModularTournament E m)
    (hR : ∀ u v, R u v → E u v) (b : (Σ i, Fin (L i+1)) ↪ V)
    (hcut : IsFeedbackVertexSet R (Finset.univ.map b))
    (hwrap : ∀ i, R (b ⟨i,Fin.last (L i)⟩) (b ⟨i,0⟩))
    (hstep : ∀ i (j : Fin (L i)), R (b ⟨i,j.castSucc⟩) (b ⟨i,j.succ⟩)) :
    Fintype.card I = (directedTriangles R).card := by
  classical
  let tri (i : I) := Finset.univ.map (show Fin (L i+1) ↪ V from
    ⟨fun j => b ⟨i,j⟩, fun _ _ h => by cases b.injective h; rfl⟩)
  have htri (i : I) : IsDirectedTriangle R (tri i) :=
    cycle_in_modular_is_triangle hmod hR _ (hwrap i) (hstep i)
  let f (i : I) : directedTriangles R := ⟨tri i, mem_directedTriangles.mpr (htri i)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hm : b ⟨i,0⟩ ∈ tri i := Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have h : tri i = tri j := congrArg Subtype.val hij
      rw [h] at hm
      obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hm
      exact (congrArg Sigma.fst (b.injective hk)).symm
    · intro T
      have ht := mem_directedTriangles.mp T.property
      have hmeet : ∃ w ∈ T.val, w ∈ Finset.univ.map b := by
        by_contra! hn
        obtain ⟨_,a,b',c,he,hab,hbc,hca⟩ := ht
        have hna : a ∉ Finset.univ.map b := hn _ (he ▸ by simp)
        have hnb : b' ∉ Finset.univ.map b := hn _ (he ▸ by simp)
        have hnc : c ∉ Finset.univ.map b := hn _ (he ▸ by simp)
        exact hcut a (((Relation.TransGen.single ⟨hab,hnb⟩).tail ⟨hbc,hnc⟩).tail ⟨hca,hna⟩)
      obtain ⟨w,hw,hws⟩ := hmeet
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp hws
      refine ⟨i, Subtype.ext ?_⟩
      by_contra hn
      exact Finset.disjoint_left.mp
        (hmod.2.2 _ (mem_directedTriangles.mpr (triangle_mono hR (htri i)))
          _ (mem_directedTriangles.mpr (triangle_mono hR ht)) hn)
        (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩) hw
  rw [← Fintype.card_coe]
  exact Fintype.card_of_bijective hf

omit [Fintype V] in
private theorem active_triangle_pins {E : V → V → Prop} (hE : IsTournament E)
    {T : Finset V} (hT : IsDirectedTriangle E T) :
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

private theorem disjoint_pin_moment {A I : Type*} [Fintype A] [DecidableEq A]
    (p : V → A → ℝ) (hp : ∀ v, ∑ a, p v a = 1)
    (s : I → Finset V) (a : I → V → A) (T : Finset I)
    (hT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (s i) (s j))
    (S : Finset V) (b : V → A) (hS : ∀ i ∈ T, Disjoint S (s i)) (β : ℝ) :
    (∑ x : V → A, if (∀ v ∈ S, x v = b v) then
      productMass p x * ∏ i ∈ T, (if (∀ v ∈ s i, x v = a i v) then β else 1) else 0) =
      (∏ v ∈ S, p v (b v)) * ∏ i ∈ T, (1 + (β - 1) * ∏ v ∈ s i, p v (a i v)) := by
  classical
  induction T using Finset.induction_on generalizing S b with
  | empty => simpa using productMass_cylinder p hp S b
  | @insert i T hi ih =>
    have hit : ∀ j ∈ T, Disjoint (s i) (s j) := fun j hj =>
      hT i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
    have hSt : ∀ j ∈ T, Disjoint S (s j) := fun j hj => hS j (Finset.mem_insert_of_mem hj)
    have hSi := hS i (Finset.mem_insert_self _ _)
    have ht : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Disjoint (s j) (s k) :=
      fun j hj k hk => hT j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    let b' (v : V) := if v ∈ S then b v else a i v
    have hmerge (x : V → A) : (∀ v ∈ S ∪ s i, x v = b' v) ↔
        (∀ v ∈ S, x v = b v) ∧ (∀ v ∈ s i, x v = a i v) := by
      have hn v (hv : v ∈ s i) : v ∉ S := fun hm => Finset.disjoint_left.mp hSi hm hv
      constructor
      · intro h
        exact ⟨fun v hv => by simpa [b', hv] using h v (Finset.mem_union_left _ hv),
          fun v hv => by simpa [b', hn v hv] using h v (Finset.mem_union_right _ hv)⟩
      · rintro ⟨h₁,h₂⟩ v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · simpa [b', hv] using h₁ v hv
        · simpa [b', hn v hv] using h₂ v hv
    have hprod : (∏ v ∈ S ∪ s i, p v (b' v)) =
        (∏ v ∈ S, p v (b v)) * ∏ v ∈ s i, p v (a i v) := by
      rw [Finset.prod_union hSi]
      congr 1
      · exact Finset.prod_congr rfl fun v hv => by simp [b', hv]
      · exact Finset.prod_congr rfl fun v hv => by
          have hn : v ∉ S := fun hm => Finset.disjoint_left.mp hSi hm hv
          simp [b', hn]
    let F (x : V → A) := productMass p x * ∏ j ∈ T, (if (∀ v ∈ s j, x v = a j v) then β else 1)
    have hsplit : (∑ x : V → A, if (∀ v ∈ S, x v = b v) then
        productMass p x * ∏ j ∈ insert i T, (if (∀ v ∈ s j, x v = a j v) then β else 1) else 0) =
        (∑ x, if (∀ v ∈ S, x v = b v) then F x else 0) +
        (β - 1) * (∑ x, if (∀ v ∈ S ∪ s i, x v = b' v) then F x else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [hmerge, Finset.prod_insert hi]
      by_cases h₁ : ∀ v ∈ S, x v = b v
      · by_cases h₂ : ∀ v ∈ s i, x v = a i v
        · rw [if_pos h₁, if_pos h₁, if_pos h₂, if_pos (And.intro h₁ h₂)]
          unfold F
          ring
        · rw [if_pos h₁, if_pos h₁, if_neg h₂, if_neg (fun h => h₂ h.2)]
          simp [F]
      · rw [if_neg h₁, if_neg h₁, if_neg (fun h => h₁ h.1)]
        simp
    rw [hsplit, ih ht S b hSt, ih ht (S ∪ s i) b'
      (fun j hj => Finset.disjoint_union_left.mpr ⟨hSt j hj, hit j hj⟩),
      hprod, Finset.prod_insert hi]
    ring

variable {Γ Ω : Type*} [Group Γ] [Fintype Γ] [Fintype Ω] [DecidableEq Ω]
  [Nonempty Ω] [MulAction Γ Ω]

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

theorem observerAlphaScore_modular {E : V → V → Prop} {m : ℕ} [Nonempty V]
    (hmod : ModularTournament E m) (reference : Ω) (α : ℝ) :
    observerAlphaScore E reference Γ α =
      (1 + (cycleMeasureFactor Γ Ω α - 1) / (Fintype.card V : ℝ)^3)^m := by
  classical
  let β := cycleMeasureFactor Γ Ω α
  let triangles := directedTriangles E
  let A (p : V → V) := directedTriangles (fun u v => E u v ∧ p v = u)
  have hA (parent : V → V) :
      (Fintype.card (V → Γ) : ℝ)⁻¹ *
        (∑ g : V → Γ, fixedPointMoment α (numFixedPoints E reference (fun v => (parent v, g v)))) =
      β ^ (A parent).card := by
    obtain ⟨I, hI, _, b, hw, hs, hcut, _⟩ :=
      group_active_cycle_count E reference (fun v => (parent v, (1 : Γ)))
    letI := hI
    simp only [fixedPointMoment]
    rw [graph_alpha_measure_given_cover E reference parent α b hcut hw hs]
    congr 1
    exact cycle_cover_triangle_card hmod (fun _ _ h => h.1) b hcut hw hs
  let pin (T : triangles) : V → V :=
    (active_triangle_pins hmod.1 (mem_directedTriangles.mp T.property)).choose
  have hpin (T : triangles) (p : V → V) :
      T.val ∈ A p ↔ ∀ v ∈ T.val, p v = pin T v :=
    mem_directedTriangles.trans ((active_triangle_pins hmod.1
      (mem_directedTriangles.mp T.property)).choose_spec p)
  have hpins (x : V → V) :
      (∏ T : triangles, (if (∀ v ∈ T.val, x v = pin T v) then β else 1)) =
        β ^ (A x).card := by
    simp_rw [← hpin]
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    let bij : {T : triangles // T.val ∈ A x} ≃ ↥(A x) :=
      { toFun := fun T => ⟨T.1.1,T.2⟩
        invFun := fun T => ⟨⟨T.1, mem_directedTriangles.mpr
          (triangle_mono (fun _ _ h => h.1) (mem_directedTriangles.mp T.2))⟩,T.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr ((Equiv.subtypeEquivRight (fun _ => by simp)).trans bij)
  let p (_ _ : V) : ℝ := (Fintype.card V : ℝ)⁻¹
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := V)
  have hp : ∀ v, ∑ a, p v a = 1 := by intro v; simp [p,hV]
  have hprod (x : V → V) : productMass p x = (Fintype.card (V → V) : ℝ)⁻¹ := by
    simp [productMass, p, Fintype.card_fun, inv_pow]
  have hl (T : triangles) : (∏ v ∈ T.val, p v (pin T v)) = 1 / (Fintype.card V : ℝ)^3 := by
    simp [p, (mem_directedTriangles.mp T.property).1, inv_pow, one_div]
  have he := disjoint_pin_moment p hp (fun T : triangles => T.val) pin Finset.univ
    (fun i _ j _ hn => hmod.2.2 _ i.property _ j.property (fun e => hn (Subtype.ext e)))
    ∅ id (fun _ _ => by simp) β
  simp only [Finset.not_mem_empty, false_implies, implies_true, if_true, Finset.prod_empty,
    one_mul, hpins, hprod, hl, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at he
  rw [observerAlphaScore_parent_sum]
  simp_rw [hA]
  rw [he, hmod.2.1]
  congr 2
  ring

theorem group_modular_exact_zero_budget_success {E : V → V → Prop} {m : ℕ} [Nonempty V]
    [DecidableEq Γ] (hmod : ModularTournament E m) (reference : Ω) :
    groupOperationalSuccess E reference Γ =
      (1 - kappa Γ Ω / (Fintype.card V : ℝ)^3)^m := by
  rw [groupOperationalSuccess, observerAlphaScore_modular hmod, cycleMeasureFactor_zero]
  ring_nf

theorem graph_alpha_measure_three_regimes {E D : V → V → Prop} [Nonempty V]
    [MulAction.IsPretransitive Γ Ω] (hΩ : 2 ≤ Fintype.card Ω) (hD : DAG D)
    (hmod : ModularTournament E 1) (reference : Ω) (α : ℝ) :
    observerAlphaScore D reference Γ α = 1 ∧ observerAlphaScore E reference Γ 1 = 1 ∧
    observerAlphaScore E reference Γ α =
      1 + (cycleMeasureFactor Γ Ω α - 1) / (Fintype.card V : ℝ)^3 ∧
    (α < 1 → observerAlphaScore E reference Γ α < 1) ∧
    (1 < α → 1 < observerAlphaScore E reference Γ α) := by
  have hc : (0 : ℝ) < (Fintype.card V : ℝ)^3 := by positivity
  have he := observerAlphaScore_modular (Γ := Γ) hmod reference α
  rw [pow_one] at he
  refine ⟨observerAlphaScore_dag hD reference α, observerAlphaScore_topology_neutral E reference,
    he, fun h => ?_, fun h => ?_⟩
  · rw [he]
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr (cycleMeasureFactor_lt_one_of_lt_one Γ Ω hΩ h)) hc]
  · rw [he]
    linarith [div_pos (sub_pos.mpr (cycleMeasureFactor_gt_one_of_gt_one Γ Ω hΩ h)) hc]

private theorem binary_likelihood_regimes (μ score : Bool → ℝ)
    (hμ₀ : 0 < μ false) (hμ₁ : 0 < μ true) (hs : ∀ w, 0 ≤ score w) :
    (score true < score false →
      Tendsto (worldPosterior μ score (· = false)) atTop (nhds 1)) ∧
    (score false < score true →
      Tendsto (worldPosterior μ score (· = true)) atTop (nhds 1)) ∧
    (score false = score true → 0 < score true → ∀ N,
      worldPosterior μ score (· = false) N = μ false / (μ false + μ true)) := by
  have hm (w : Bool) : 0 ≤ μ w := by cases w; exact hμ₀.le; exact hμ₁.le
  refine ⟨fun hl => ?_, fun hl => ?_, fun he hp N => ?_⟩
  · have hpos : 0 < priorMass μ (· = false) := by simpa [priorMass, Fintype.sum_bool] using hμ₀
    exact (finite_strict_class_selection μ score (· = false) hm hs hpos _ ((hs true).trans_lt hl)
      (fun w hw => hw ▸ rfl) (fun w hw => by cases w <;> simp_all)).1
  · have hpos : 0 < priorMass μ (· = true) := by simpa [priorMass, Fintype.sum_bool] using hμ₁
    exact (finite_strict_class_selection μ score (· = true) hm hs hpos _ ((hs false).trans_lt hl)
      (fun w hw => hw ▸ rfl) (fun w hw => by cases w <;> simp_all)).1
  · simp only [worldPosterior, selectedMass, priorMass, worldEvidence, Fintype.sum_bool,
      he, if_true, if_false, Bool.true_eq_false, add_zero, zero_add]
    rw [← add_mul, mul_div_mul_right _ _ (pow_pos hp N).ne', add_comm (μ true)]

omit [Nonempty Ω] [DecidableEq Ω] in
private theorem observerAlphaScore_nonneg (E : V → V → Prop) (reference : Ω) (α : ℝ) :
    0 ≤ observerAlphaScore E reference Γ α := by
  classical
  unfold observerAlphaScore
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  split_ifs
  · rfl
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem graph_alpha_posterior_three_regimes {D E : V → V → Prop} [Nonempty V]
    [MulAction.IsPretransitive Γ Ω] (hΩ : 2 ≤ Fintype.card Ω) (hD : DAG D)
    (hmod : ModularTournament E 1) (reference : Ω) (α : ℝ) (μ : Bool → ℝ)
    (hμ₀ : 0 < μ false) (hμ₁ : 0 < μ true) :
    let score := fun w => observerAlphaScore (if w then E else D) reference Γ α
    (α < 1 → Tendsto (worldPosterior μ score (· = false)) atTop (nhds 1)) ∧
    (α = 1 → ∀ N, worldPosterior μ score (· = false) N = μ false / (μ false + μ true)) ∧
    (1 < α → Tendsto (worldPosterior μ score (· = true)) atTop (nhds 1)) := by
  let score (w : Bool) := observerAlphaScore (if w then E else D) reference Γ α
  have hd : score false = 1 := observerAlphaScore_dag hD reference α
  obtain ⟨_, h1, _, hlt, hgt⟩ := graph_alpha_measure_three_regimes (Γ := Γ) hΩ hD hmod reference α
  have ⟨hl, hr, he⟩ := binary_likelihood_regimes μ score hμ₀ hμ₁
    (fun _ => observerAlphaScore_nonneg _ reference α)
  refine ⟨fun ha => hl (by simpa [score, hd] using hlt ha), ?_,
    fun ha => hr (by simpa [score, hd] using hgt ha)⟩
  intro ha
  apply he
  · rw [hd]
    simp [score, ha, h1]
  · simp [score, ha, h1]

private theorem bonferroni_gap_arithmetic {κ op : ℝ} {n m : ℕ}
    (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hm : 1 ≤ m) (hn : 3*m ≤ n)
    (ho : let p := κ / (n : ℝ)^3
      op ≤ 1 - (m + 1 : ℝ) * p + (m : ℝ) * (m + 1 : ℝ) / 2 * p^2) :
    op ≤ (1 - κ / (n : ℝ)^3)^m - (26/27 : ℝ) * (κ / (n : ℝ)^3) := by
  let p := κ / (n : ℝ)^3
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : 3 * (m : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (3 : ℝ) ≤ n := by linarith
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hD : 0 < (n : ℝ)^3 := by positivity
  have hp1 : p ≤ 1 := by
    exact div_le_one_of_le₀ (hκ₁.trans (one_le_pow₀ (by linarith : (1 : ℝ) ≤ n))) hD.le
  have hmn : (m : ℝ) * (m + 1 : ℝ) ≤ 2 * ((n : ℝ) / 3)^2 := by
    nlinarith [mul_le_mul (show (m : ℝ) ≤ n/3 by linarith)
      (show (m : ℝ) + 1 ≤ 2 * (n/3) by linarith) (by positivity) (by positivity)]
  have hbound : ((m : ℝ) * (m + 1 : ℝ) / 2) * p ≤ 1/27 := by
    change ((m : ℝ) * (m + 1 : ℝ) / 2) * (κ / (n : ℝ)^3) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ hD]
    have hmul := mul_le_mul_of_nonneg_left hκ₁
      (show 0 ≤ (m : ℝ) * (m + 1 : ℝ) / 2 by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg (n : ℝ))]
  have hbern : 1 - (m : ℝ) * p ≤ (1-p)^m := by
    simpa only [mul_neg, ← sub_eq_add_neg] using
      (one_add_mul_le_pow (a := -p) (by linarith : (-2 : ℝ) ≤ -p) m)
  have hmul := mul_le_mul_of_nonneg_right hbound hp
  change op ≤ (1-p)^m - (26/27 : ℝ)*p
  change op ≤ 1 - (m + 1 : ℝ) * p + (m : ℝ) * (m + 1 : ℝ) / 2 * p^2 at ho
  nlinarith only [ho, hmul, hbern]

/-- The uniform Bonferroni deficit once the individual and pairwise triangle
failure masses have been established. -/
theorem group_excess_triangles_gap_of_events {X I : Type*} [Fintype X] [DecidableEq I]
    {κ op : ℝ} {n m : ℕ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hm : 1 ≤ m) (hn : 3*m ≤ n)
    (weight : X → ℝ) (hw : ∀ x, 0 ≤ weight x) (T : Finset I) (hT : T.card = m+1)
    (A : I → X → Prop)
    (hsingle : ∀ i ∈ T, finiteEventMass weight (A i) = κ / (n : ℝ)^3)
    (hpair : ∀ ij ∈ T.offDiag, finiteEventMass weight (fun x => A ij.1 x ∧ A ij.2 x) ≤
      (κ / (n : ℝ)^3)^2)
    (hoper : op ≤ 1 - finiteEventMass weight (fun x => ∃ i ∈ T, A i x)) :
    op ≤ (1 - κ / (n : ℝ)^3)^m - (26/27 : ℝ) * (κ / (n : ℝ)^3) := by
  classical
  let p := κ / (n : ℝ)^3
  have hfirst : (∑ i ∈ T, finiteEventMass weight (A i)) = (m + 1 : ℝ) * p := by
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul, hT]
    push_cast
    rfl
  have hsecond : (∑ ij ∈ T.offDiag, finiteEventMass weight (fun x => A ij.1 x ∧ A ij.2 x)) ≤
      (m : ℝ) * (m + 1 : ℝ) * p^2 := by
    refine (Finset.sum_le_sum hpair).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, hT]
    rw [Nat.succ_mul, Nat.add_sub_cancel]
    push_cast
    rfl
  have hb := bonferroni_two_lower_bound weight hw T A
  rw [hfirst] at hb
  apply bonferroni_gap_arithmetic hκ hκ₁ hm hn
  change op ≤ 1 - (m + 1 : ℝ) * p + (m : ℝ) * (m + 1 : ℝ) / 2 * p^2
  linarith only [hb, hoper, hsecond]

private noncomputable def uniformMean {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x, f x

private theorem uniformMean_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (f : Y → ℝ) : uniformMean (fun x => f (e x)) = uniformMean f := by
  rw [uniformMean, uniformMean, Fintype.card_congr e, e.sum_comp f]

private theorem uniformMean_prod {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) :
    uniformMean (fun p : X × Y => f p.1 * g p.2) = uniformMean f * uniformMean g := by
  rw [uniformMean, Fintype.card_prod, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    uniformMean, uniformMean, Nat.cast_mul, mul_inv]
  ring

private theorem uniformMean_one {X : Type*} [Fintype X] [Nonempty X] :
    uniformMean (fun _ : X => 1) = 1 := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
  simp [uniformMean, hX]

private theorem uniformMean_embed {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
    (c : J ↪ V) (f : (J → A) → ℝ) :
    uniformMean (fun x : V → A => f (fun j => x (c j))) = uniformMean f := by
  classical
  let e1 := Equiv.ofInjective c c.injective
  let B := {v // v ∉ Set.range c} → A
  let e : (V → A) ≃ (J → A) × B :=
    (Equiv.piEquivPiSubtypeProd (fun v : V => v ∈ Set.range c) (fun _ => A)).trans
      (Equiv.prodCongr (Equiv.arrowCongr e1.symm (Equiv.refl A)) (Equiv.refl B))
  change uniformMean (fun x : V → A => f (e x).1) = _
  rw [uniformMean_equiv e (fun p => f p.1)]
  simpa only [mul_one, uniformMean_one] using uniformMean_prod f (fun _ : B => 1)

private theorem uniformMean_disjoint_embeds {I J A : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype A] [Nonempty A] (c : I ↪ V) (d : J ↪ V)
    (h : ∀ i j, c i ≠ d j) (f : (I → A) → ℝ) (g : (J → A) → ℝ) :
    uniformMean (fun x : V → A => f (fun i => x (c i)) * g (fun j => x (d j))) =
    uniformMean f * uniformMean g := by
  let a : I ⊕ J ↪ V :=
    ⟨Sum.elim c d, by
      rintro (i | j) (k | l) he
      · exact congrArg Sum.inl (c.injective he)
      · exact (h i l he).elim
      · exact (h k j he.symm).elim
      · exact congrArg Sum.inr (d.injective he)⟩
  let e := Equiv.sumArrowEquivProdArrow I J A
  change uniformMean (fun x : V → A =>
    (fun y => f (e y).1 * g (e y).2) (fun j => x (a j))) = _
  exact (uniformMean_embed a (fun y => f (e y).1 * g (e y).2)).trans
    ((uniformMean_equiv e (fun p => f p.1 * g p.2)).trans (uniformMean_prod f g))

omit [Fintype V] in
private theorem triangle_embedding {E : V → V → Prop} {T : Finset V}
    (hE : IsTournament E) (hT : IsDirectedTriangle E T) :
    ∃ c : Fin 3 ↪ V, Finset.univ.map c = T ∧ ∀ i, E (c i) (c (finRotate 3 i)) := by
  obtain ⟨_, a,b,c,rfl,hab,hbc,hca⟩ := hT
  obtain ⟨h₁,h₂,h₃⟩ := triangle_vertices_distinct E hE hab hbc hca
  let f : Fin 3 → V := ![a,b,c]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm]
  refine ⟨⟨f,hf⟩, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp [f]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  · intro j
    fin_cases j
    · exact hab
    · exact hbc
    · exact hca

private def triangleBadLocal [DecidableEq Γ] (c : Fin 3 ↪ V) (x : Fin 3 → V × Γ) : Prop :=
  (∀ i : Fin 3, (x (finRotate 3 i)).1 = c i) ∧
    fixCount Ω (cycleProd (fun i : Fin 3 => (x (finRotate 3 i)).2)) = 0

open scoped Classical in
omit [DecidableEq V] [Nonempty Ω] in
private theorem triangleBadLocal_mass [Nonempty V] [DecidableEq Γ] (c : Fin 3 ↪ V) :
    uniformMean (fun x : Fin 3 → V × Γ => if triangleBadLocal (Ω := Ω) c x then 1 else 0) =
      kappa Γ Ω / (Fintype.card V : ℝ)^3 := by
  classical
  let bad (g : Fin 3 → Γ) := fixCount Ω (cycleProd g) = 0
  let vals : {x : Fin 3 → V × Γ // triangleBadLocal (Ω := Ω) c x} ≃
      {g : Fin 3 → Γ // bad g} :=
    { toFun := fun x => ⟨fun i => (x.1 (finRotate 3 i)).2, x.2.2⟩
      invFun := fun g => ⟨fun j => (c ((finRotate 3).symm j), g.1 ((finRotate 3).symm j)), by
        exact ⟨fun j => by simp only [Equiv.symm_apply_apply], by simpa [bad] using g.2⟩⟩
      left_inv := fun x => Subtype.ext (funext fun j => by
        have h := x.2.1 ((finRotate 3).symm j)
        simp only [Equiv.apply_symm_apply] at h
        simp only [Equiv.apply_symm_apply, ← h, Prod.eta])
      right_inv := fun g => Subtype.ext (funext fun i => congrArg g.1 ((finRotate 3).symm_apply_apply i)) }
  have hsum : (∑ x : Fin 3 → V × Γ, if triangleBadLocal (Ω := Ω) c x then (1 : ℝ) else 0) =
      Fintype.card {g : Fin 3 → Γ // bad g} := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_coe]
    exact_mod_cast Fintype.card_congr
      ((Equiv.subtypeEquivRight (fun x => by simp)).trans vals)
  rw [uniformMean, hsum, ← group_cycle_frustration_exact (Γ := Γ) Ω 2]
  change _ = ((Fintype.card {g : Fin 3 → Γ // bad g} : ℝ) / Fintype.card (Fin 3 → Γ)) /
    (Fintype.card V : ℝ)^3
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Nat.cast_pow, Nat.cast_mul]
  rw [mul_pow, mul_inv, div_div, div_eq_inv_mul, mul_inv]
  ring

omit [Fintype Γ] [Nonempty Ω] in
private theorem triangleBad_forces_zero [DecidableEq Γ] {E : V → V → Prop}
    (reference : Ω) (x : LocalGroupTrial V Γ) (c : Fin 3 ↪ V)
    (he : ∀ i, E (c i) (c (finRotate 3 i)))
    (hb : triangleBadLocal (Ω := Ω) c (fun j => x (c j))) :
    numFixedPoints E reference x = 0 := by
  classical
  rw [numFixedPoints, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro state _ hstate
  let g (i : Fin 3) := (x (c (finRotate 3 i))).2
  have h (i : Fin 3) : state (c (finRotate 3 i)) = g i • state (c i) := by
    have hp := hb.1 i
    have hh := hstate (c (finRotate 3 i))
    change state _ = (x _).2 • (if E (x _).1 _ then state (x _).1 else reference) at hh
    rw [hp, if_pos (he i)] at hh
    exact hh
  have hcyc : IsGroupCycleState g (fun j => state (c j)) := by
    constructor
    · simpa only [finRotate_last] using h (Fin.last 2)
    · intro i
      simpa only [show finRotate 3 i.castSucc = i.succ from finRotate_of_lt i.isLt] using h i.castSucc
  have hz : fixCount Ω (cycleProd g) = 0 := hb.2
  rw [fixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  let fixed := cycleStateEquiv g ⟨_,hcyc⟩
  exact hz (Finset.mem_univ fixed.1) fixed.2

omit [Fintype V] in
private theorem active_triangles_disjoint {R : V → V → Prop}
    (hunique : ∀ u u' v, R u v → R u' v → u = u')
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

omit [Fintype V] [Fintype Γ] [Nonempty Ω] in
private theorem triangleBad_activates [DecidableEq Γ] {E : V → V → Prop}
    (x : LocalGroupTrial V Γ) (c : Fin 3 ↪ V)
    (he : ∀ i, E (c i) (c (finRotate 3 i)))
    (hb : triangleBadLocal (Ω := Ω) c (fun j => x (c j))) :
    IsDirectedTriangle (activeGroupEdge E x) (Finset.univ.map c) := by
  refine ⟨by simp,c 0,c 1,c 2,?_,⟨he 0,hb.1 0⟩,⟨he 1,hb.1 1⟩,⟨he 2,hb.1 2⟩⟩
  ext v
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

open scoped Classical in
private theorem weighted_event_uniform {X : Type*} [Fintype X] (P : X → Prop) :
    finiteEventMass (fun _ => (Fintype.card X : ℝ)⁻¹) P =
      uniformMean (fun x => if P x then 1 else 0) := by
  classical
  rw [finiteEventMass, uniformMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : P x <;> simp [hx]

omit [Nonempty Ω] in
private theorem triangleBad_mass [DecidableEq Γ] [Nonempty V] (c : Fin 3 ↪ V) :
    finiteEventMass (trialGroupMass (V := V) (Γ := Γ))
      (fun x => triangleBadLocal (Ω := Ω) c (fun j => x (c j))) =
        kappa Γ Ω / (Fintype.card V : ℝ)^3 := by
  classical
  let f (vals : Fin 3 → V × Γ) : ℝ := if triangleBadLocal (Ω := Ω) c vals then 1 else 0
  unfold trialGroupMass
  rw [weighted_event_uniform]
  change uniformMean (fun x : LocalGroupTrial V Γ => f (fun j => x (c j))) = _
  exact (uniformMean_embed c f).trans (triangleBadLocal_mass (Γ := Γ) (Ω := Ω) c)

set_option maxHeartbeats 1000000 in
omit [Nonempty Ω] in
theorem group_excess_triangles_gap [Nonempty V] [DecidableEq Γ]
    [MulAction.IsPretransitive Γ Ω] {E : V → V → Prop} (hE : IsTournament E)
    (hΩ : 2 ≤ Fintype.card Ω) (reference : Ω) {m : ℕ}
    (hm : 1 ≤ m) (hn : 3*m ≤ Fintype.card V) (ht : m+1 ≤ (directedTriangles E).card) :
    let p := kappa Γ Ω / (Fintype.card V : ℝ)^3
    groupOperationalSuccess E reference Γ ≤ (1-p)^m - (26/27 : ℝ)*p := by
  classical
  obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq ht
  let c (i : T) := (triangle_embedding hE (mem_directedTriangles.mp (hT i.property))).choose
  have hcset (i : T) : Finset.univ.map (c i) = i.1 :=
    (triangle_embedding hE (mem_directedTriangles.mp (hT i.property))).choose_spec.1
  have hce (i : T) : ∀ j, E (c i j) (c i (finRotate 3 j)) :=
    (triangle_embedding hE (mem_directedTriangles.mp (hT i.property))).choose_spec.2
  let A (i : T) (x : LocalGroupTrial V Γ) := triangleBadLocal (Ω := Ω) (c i) (fun j => x (c i j))
  have hsingle (i : T) :
      finiteEventMass (trialGroupMass (V := V) (Γ := Γ)) (A i) =
        kappa Γ Ω / (Fintype.card V : ℝ)^3 :=
    triangleBad_mass (Γ := Γ) (Ω := Ω) (c i)
  have hpair (i j : T) (hne : i ≠ j) :
      finiteEventMass (trialGroupMass (V := V) (Γ := Γ)) (fun x => A i x ∧ A j x) ≤
        (kappa Γ Ω / (Fintype.card V : ℝ)^3)^2 := by
    by_cases hd : Disjoint i.1 j.1
    · have hsep (a b : Fin 3) : c i a ≠ c j b := fun h =>
        Finset.disjoint_left.mp hd
          (show c i a ∈ i.1 by rw [← hcset i]; exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
          (show c i a ∈ j.1 by rw [← hcset j]; exact Finset.mem_map.mpr ⟨b,Finset.mem_univ _,h.symm⟩)
      unfold trialGroupMass
      rw [weighted_event_uniform]
      have hcongr (x : LocalGroupTrial V Γ) : (if A i x ∧ A j x then (1 : ℝ) else 0) =
          (if A i x then 1 else 0) * (if A j x then 1 else 0) := by
        by_cases ha : A i x <;> by_cases hb : A j x <;> simp [ha,hb]
      let f (vals : Fin 3 → V × Γ) : ℝ := if triangleBadLocal (Ω := Ω) (c i) vals then 1 else 0
      let g (vals : Fin 3 → V × Γ) : ℝ := if triangleBadLocal (Ω := Ω) (c j) vals then 1 else 0
      have he : uniformMean (fun x : LocalGroupTrial V Γ =>
          @ite ℝ (A i x ∧ A j x) (Classical.propDecidable _) 1 0) =
          uniformMean (fun x : LocalGroupTrial V Γ => f (fun a => x (c i a)) * g (fun a => x (c j a))) := by
        apply congrArg uniformMean
        funext x
        convert hcongr x using 1
        by_cases hx : A i x ∧ A j x
        · rw [if_pos hx, if_pos hx]
        · rw [if_neg hx, if_neg hx]
      apply le_of_eq
      refine he.trans ((uniformMean_disjoint_embeds (c i) (c j) hsep f g).trans ?_)
      change uniformMean _ * uniformMean _ = _
      exact (congrArg₂ (· * ·) (triangleBadLocal_mass (Γ := Γ) (Ω := Ω) (c i))
        (triangleBadLocal_mass (Γ := Γ) (Ω := Ω) (c j))).trans
        (pow_two _).symm
    · have hnone (x : LocalGroupTrial V Γ) : ¬ (A i x ∧ A j x) := by
        rintro ⟨ha,hb⟩
        apply hd
        rw [← hcset i, ← hcset j]
        exact active_triangles_disjoint (fun _ _ _ h₁ h₂ => h₁.2.symm.trans h₂.2)
          (triangleBad_activates x (c i) (hce i) ha) (triangleBad_activates x (c j) (hce j) hb)
          (by rw [hcset i,hcset j]; exact fun h => hne (Subtype.ext h))
      simp [finiteEventMass, hnone, sq_nonneg]
  have hoper : groupOperationalSuccess E reference Γ ≤
      1 - finiteEventMass (trialGroupMass (V := V) (Γ := Γ)) (fun x => ∃ i : T, A i x) := by
    rw [← trialGroupMass_sum (V := V) (Γ := Γ)]
    unfold groupOperationalSuccess observerAlphaScore finiteEventMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : ∃ i : T, A i x
    · obtain ⟨i,hi⟩ := hx
      have hz := triangleBad_forces_zero reference x (c i) (hce i) hi
      simp only [if_pos (show ∃ i : T, A i x from ⟨i,hi⟩), hz, if_true, mul_zero, sub_self, le_refl]
    · simp only [hx,if_false,sub_zero]
      by_cases hz : numFixedPoints E reference x = 0
      · rw [if_pos hz, mul_zero]
        exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · simp [hz]
  have hκ := kappa_pos_lt_one Γ Ω hΩ
  refine group_excess_triangles_gap_of_events (hκ.1.1.trans_le hκ.1.2).le hκ.2.le hm hn
    trialGroupMass (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.univ : Finset T)
    (by simpa using hc) A (fun i _ => hsingle i) ?_ ?_
  · intro ij hij
    exact hpair _ _ (Finset.mem_offDiag.mp hij).2.2
  · simpa using hoper

omit [Nonempty Ω] in
private theorem groupOperationalSuccess_non_dag_lt_one [Nonempty V] [DecidableEq Γ]
    [MulAction.IsPretransitive Γ Ω] {E : V → V → Prop} (hE : IsTournament E) (hd : ¬ DAG E)
    (hΩ : 2 ≤ Fintype.card Ω) (reference : Ω) :
    groupOperationalSuccess E reference Γ < 1 := by
  classical
  have hex : (directedTriangles E).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun h => hd ((tournament_dag_iff_no_triangles hE).mpr h))
  obtain ⟨T,hT⟩ := hex
  obtain ⟨c,_,he⟩ := triangle_embedding hE (mem_directedTriangles.mp hT)
  have hbad : ∃ x : LocalGroupTrial V Γ, numFixedPoints E reference x = 0 := by
    have hp : 0 < kappa Γ Ω / (Fintype.card V : ℝ)^3 := by
      have h := (kappa_pos_lt_one Γ Ω hΩ).1
      exact div_pos (h.1.trans_le h.2) (by positivity)
    have hlocal : ∃ vals : Fin 3 → V × Γ, triangleBadLocal (Ω := Ω) c vals := by
      by_contra! h
      have hmass := triangleBadLocal_mass (Γ := Γ) (Ω := Ω) c
      simp [uniformMean, h] at hmass
      linarith
    obtain ⟨vals,hvals⟩ := hlocal
    let x : LocalGroupTrial V Γ := fun v =>
      if hv : v ∈ Set.range c then vals ((Equiv.ofInjective c c.injective).symm ⟨v,hv⟩) else (v,1)
    have hx (j : Fin 3) : x (c j) = vals j := by
      unfold x
      rw [dif_pos ⟨j,rfl⟩]
      exact congrArg vals ((Equiv.ofInjective c c.injective).symm_apply_apply j)
    exact ⟨x, triangleBad_forces_zero reference x c he (by simpa only [hx] using hvals)⟩
  obtain ⟨x,hx⟩ := hbad
  have hw (x : LocalGroupTrial V Γ) : 0 < trialGroupMass x :=
    inv_pos.mpr (Nat.cast_pos.mpr localTrial_card_pos)
  rw [← trialGroupMass_sum (V := V) (Γ := Γ)]
  unfold groupOperationalSuccess observerAlphaScore
  apply Finset.sum_lt_sum
  · intro y _
    by_cases hy : numFixedPoints E reference y = 0
    · simpa only [hy,if_true,mul_zero] using (hw y).le
    · simp [hy]
  · exact ⟨x, Finset.mem_univ _, by simpa only [hx,if_true,mul_zero] using hw x⟩

/-- Operational consistency with an independent memory demand of probability `lam`. -/
noncomputable def groupMemorySuccess (E : V → V → Prop) (reference : Ω)
    (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ Ω] (m : ℕ) (lam : ℝ) : ℝ := by
  classical
  exact groupOperationalSuccess E reference Γ * (if HasMultiBitMemory E m then 1 else 1-lam)

set_option maxHeartbeats 600000 in
open scoped Classical in
/-- The full finite tournament prior, with a memory demand of strength `lam`. -/
theorem group_multimodule_phase_transition {W : Type*} [Fintype W] [Nonempty V]
    [DecidableEq Γ] [MulAction.IsPretransitive Γ Ω] (hΩ : 2 ≤ Fintype.card Ω)
    (world : W → V → V → Prop) (hE : ∀ w, IsTournament (world w))
    (reference : Ω) (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) {m : ℕ} (hm : 1 ≤ m)
    (hn : 3*m ≤ Fintype.card V) (lam : ℝ) (hlam : lam ≤ 1)
    (hD : 0 < priorMass μ (fun w => DAG (world w)))
    (hH : 0 < priorMass μ (fun w => ModularTournament (world w) m)) :
    let score := fun w => groupMemorySuccess (world w) reference Γ m lam
    let D := fun w => DAG (world w)
    let H := fun w => ModularTournament (world w) m
    let lc := groupCriticalThreshold (kappa Γ Ω) (Fintype.card V) m
    (lam < lc → Tendsto (worldPosterior μ score D) atTop (nhds 1)) ∧
    (lam = lc → Tendsto (worldPosterior μ score (fun w => D w ∨ H w)) atTop (nhds 1) ∧
      ∀ N, selectedMass μ score D N / selectedMass μ score H N = priorMass μ D / priorMass μ H) ∧
    (lc < lam → Tendsto (worldPosterior μ score H) atTop (nhds 1)) := by
  classical
  let D (w : W) := DAG (world w)
  let H (w : W) := ModularTournament (world w) m
  let score (w : W) := groupMemorySuccess (world w) reference Γ m lam
  let p := kappa Γ Ω / (Fintype.card V : ℝ)^3
  let s := (1-p)^m
  let lc := groupCriticalThreshold (kappa Γ Ω) (Fintype.card V) m
  have hk := kappa_pos_lt_one Γ Ω hΩ
  have hp : 0 < p := by dsimp [p]; exact div_pos (hk.1.1.trans_le hk.1.2) (by positivity)
  have hs : 0 < s := by
    apply pow_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (hk.2.trans_le ?_)))
    apply one_le_pow₀
    exact_mod_cast Fintype.card_pos (α := V)
  have hnn (w) : 0 ≤ score w := by
    unfold score groupMemorySuccess groupOperationalSuccess
    exact mul_nonneg (observerAlphaScore_nonneg _ reference _) (by split_ifs; norm_num; linarith)
  have hd (w) (hw : D w) : score w = 1-lam := by
    have hno : ¬HasMultiBitMemory (world w) m := by
      intro he
      have hh := multibit_memory_requires_fvs he
        (show IsFeedbackVertexSet (world w) ∅ by simpa [IsFeedbackVertexSet] using hw)
      simp at hh
      omega
    simp [score, groupMemorySuccess, groupOperationalSuccess, observerAlphaScore_dag hw reference, hno]
  have hmod (w) (hw : H w) : score w = s := by
    simp [score, groupMemorySuccess, modularTournament_has_multibit_memory hw,
      group_modular_exact_zero_budget_success hw reference, s, p]
  have hother (w) (hdw : ¬D w) (hhw : ¬H w) : score w < max (1-lam) s := by
    by_cases hw : HasMultiBitMemory (world w) m
    · have hr := min_triangles_rigidity (hE w) (fun _ hS => multibit_memory_requires_fvs hw hS)
      have hcard : m+1 ≤ (directedTriangles (world w)).card := by
        have hne : (directedTriangles (world w)).card ≠ m := fun hv => hhw (hr.2.mp hv)
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hr.1 hne.symm)
      have hb := group_excess_triangles_gap (Γ := Γ) (hE w) hΩ reference hm hn hcard
      have hlt : groupOperationalSuccess (world w) reference Γ < s :=
        hb.trans_lt (sub_lt_self _ (mul_pos (by norm_num) hp))
      simpa [score, groupMemorySuccess, hw] using hlt.trans_le (le_max_right (1-lam) s)
    · by_cases hl : lam = 1
      · simpa [score, groupMemorySuccess, hw, hl] using hs.trans_le (le_max_right (1-lam) s)
      · have hop := groupOperationalSuccess_non_dag_lt_one (Γ := Γ) (hE w) hdw hΩ reference
        have hlt : groupOperationalSuccess (world w) reference Γ * (1-lam) < 1-lam := by
          simpa only [one_mul] using mul_lt_mul_of_pos_right hop (sub_pos.mpr (lt_of_le_of_ne hlam hl))
        simpa [score, groupMemorySuccess, hw] using hlt.trans_le (le_max_left (1-lam) s)
  refine ⟨fun hl => ?_, fun hl => ?_, fun hl => ?_⟩
  · have hlt : s < 1-lam := by change lam < 1-s at hl; linarith
    exact (finite_strict_class_selection μ score D hμ hnn hD _ (hs.trans hlt) hd
      (fun w hw => by
        by_cases hh : H w
        · simpa [hmod w hh] using hlt
        · simpa [max_eq_left hlt.le] using hother w hw hh)).1
  · have he : 1-lam = s := by change lam = 1-s at hl; linarith
    have hu : 0 < priorMass μ (fun w => D w ∨ H w) := by
      apply hD.trans_le
      apply Finset.sum_le_sum
      intro w _
      change (if D w then μ w else 0) ≤ (if D w ∨ H w then μ w else 0)
      by_cases hd : D w <;> by_cases hh : H w <;> simp [hd,hh,hμ w]
    refine ⟨(finite_strict_class_selection μ score _ hμ hnn hu _ hs
      (fun w hw => hw.elim (fun hdw => (hd w hdw).trans he) (hmod w))
      (fun w hw => by simpa [he] using hother w (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h)))).1, ?_⟩
    intro N
    have mass (P : W → Prop) [DecidablePred P] (h : ∀ w, P w → score w = s) :
        selectedMass μ score P N = priorMass μ P * s^N := by
      unfold selectedMass priorMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : P w <;> simp [hw,h w]
    rw [mass D (fun w hw => (hd w hw).trans he), mass H hmod,
      mul_div_mul_right _ _ (pow_pos hs N).ne']
  · have hlt : 1-lam < s := by change 1-s < lam at hl; linarith
    exact (finite_strict_class_selection μ score H hμ hnn hH _ hs hmod
      (fun w hw => by
        by_cases hh : D w
        · simpa [hd w hh] using hlt
        · simpa [max_eq_right hlt.le] using hother w hh hw)).1

end Modular

end TongWorld.TemporalSelection
