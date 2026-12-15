import TongWorld.NoisyTournamentWindow
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Total variation limits on the full labelled tournament sample space

Every statistic agreeing with the trimer count on each modular class has the
same Poisson limit. No restriction is imposed on its values outside those
classes. The proof bounds the overlap of two probability masses from below,
so no moment estimate on the exceptional worlds is required.
-/

namespace TongWorld.TemporalSelection

open Filter Set
open scoped Classical BigOperators
noncomputable section

/-- Total variation distance for probability masses on the natural numbers. -/
def countTotalVariation (p q : ℕ → ℝ) : ℝ := (∑' m, |p m - q m|) / 2

/-- The Poisson probability of m trimers at offset t. -/
def trimerPoissonMass (t : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(Real.exp (-t) / 3)) * (Real.exp (-t) / 3) ^ m / (m.factorial : ℝ)

theorem trimerPoissonMass_hasSum (t : ℝ) : HasSum (trimerPoissonMass t) 1 := by
  let μ := Real.exp (-t) / 3
  have h : HasSum (fun m : ℕ => μ ^ m / (m.factorial : ℝ)) (Real.exp μ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial μ).hasSum
  have hs := h.mul_left (Real.exp (-μ))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hs
  exact hs.congr_fun fun m => by dsimp only [trimerPoissonMass, μ]; ring

/-- Pointwise lower bounds converging to a probability mass imply convergence
in total variation. The lower bounds need not be normalized. -/
theorem countTotalVariation_of_lower {p b : ℕ → ℕ → ℝ} {q : ℕ → ℝ}
    (hp : ∀ n, HasSum (p n) 1) (hq : HasSum q 1) (hq0 : ∀ m, 0 ≤ q m)
    (hb : ∀ n m, 0 ≤ b n m ∧ b n m ≤ p n m)
    (hlim : ∀ m, Tendsto (fun n => b n m) atTop (nhds (q m))) :
    Tendsto (fun n => countTotalVariation (p n) q) atTop (nhds 0) := by
  let f (n m : ℕ) := min (p n m) (q m)
  have h0 (n m) : 0 ≤ f n m := le_min ((hb n m).1.trans (hb n m).2) (hq0 m)
  have hle (n m) : f n m ≤ q m := min_le_right _ _
  have hs (n) : Summable (f n) :=
    Summable.of_nonneg_of_le (h0 n) (hle n) hq.summable
  have hf (m) : Tendsto (fun n => f n m) atTop (nhds (q m)) := by
    have h := (hlim m).min (tendsto_const_nhds (x := q m))
    rw [min_self] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun n => min_le_min_right _ (hb n m).2) (fun n => hle n m)
  have hoverlap : Tendsto (fun n => ∑' m, f n m) atTop (nhds 1) := by
    rw [← hq.tsum_eq]
    exact tendsto_tsum_of_dominated_convergence hq.summable hf
      (Eventually.of_forall fun n m => by rw [Real.norm_of_nonneg (h0 n m)]; exact hle n m)
  have hdist (n) : countTotalVariation (p n) q = 1 - ∑' m, f n m := by
    have hsabs : HasSum (fun m => |p n m - q m|) (1 + 1 - 2 * ∑' m, f n m) := by
      refine (((hp n).add hq).sub ((hs n).hasSum.mul_left 2)).congr_fun fun m => ?_
      dsimp only [f]
      rcases le_total (p n m) (q m) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    rw [countTotalVariation, hsabs.tsum_eq]
    ring
  simp_rw [hdist]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hoverlap

/-- A count on all labelled tournaments. -/
def tournamentCountEvent (C : ∀ n, TournamentWorld n → ℕ) (m n : ℕ)
    (w : TournamentWorld n) : Prop := C n w = m

/-- The law of the count is a probability mass function whenever the
finite nonnegative weights have positive sum. -/
theorem weighted_count_hasSum {I : Type*} [Fintype I] (W : I → ℝ) (C : I → ℕ)
    (h : 0 < ∑ i, W i) :
    HasSum (fun m => (∑ i ∈ Finset.univ.filter (fun i => C i = m), W i) / ∑ i, W i) 1 := by
  have hi (i : I) : HasSum (fun m => if C i = m then W i else 0) (W i) := by
    simpa only [eq_comm] using hasSum_ite_eq (C i) (W i)
  have hsum := (hasSum_sum (s := Finset.univ) (fun i _ => hi i)).div_const (∑ i, W i)
  rw [div_self h.ne'] at hsum
  exact hsum.congr_fun (fun m => by rw [Finset.sum_filter])

/-- The criterion on a statistic is local to the modular classes. -/
def CountsModularTrimers (C : ∀ n, TournamentWorld n → ℕ) : Prop :=
  ∀ n m (w : TournamentWorld n), modularClass m n w → C n w = m

/-- Total variation convergence for an arbitrary nonnegative tournament weight,
given the individual modular class limits. -/
theorem tournament_count_tv_of_class_limits (W : ∀ n, TournamentWorld n → ℝ)
    (hW : ∀ n w, 0 ≤ W n w) (hpos : ∀ n, 0 < ∑ w, W n w) (t : ℝ)
    (hclass : ∀ m, Tendsto (fun n =>
      (∑ w ∈ Finset.univ.filter (modularClass m n), W n w) / ∑ w, W n w)
      atTop (nhds (trimerPoissonMass t m)))
    (C : ∀ n, TournamentWorld n → ℕ) (hC : CountsModularTrimers C) :
    Tendsto (fun n => countTotalVariation
      (fun m => (∑ w ∈ Finset.univ.filter (tournamentCountEvent C m n), W n w) / ∑ w, W n w)
      (trimerPoissonMass t)) atTop (nhds 0) := by
  have hset (n m : ℕ) : Finset.univ.filter (tournamentCountEvent C m n) =
      Finset.univ.filter (fun w : TournamentWorld n => C n w = m) := by
    ext w
    simp [tournamentCountEvent]
  simp_rw [hset]
  refine countTotalVariation_of_lower (fun n => weighted_count_hasSum (W n) (C n) (hpos n))
    (trimerPoissonMass_hasSum t) (fun m => by unfold trimerPoissonMass; positivity) ?_ hclass
  intro n m
  refine ⟨div_nonneg (Finset.sum_nonneg fun w _ => hW n w) (hpos n).le, ?_⟩
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun w _ _ => hW n w)) (hpos n).le
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC n m w (Finset.mem_filter.mp hw).2⟩

/-- Total variation at the fallible-record critical window, including arbitrary
positive contrasts and penalties tending to zero. -/
theorem noisy_tournament_count_tv (κ a b : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (hb : ∀ n, b n ∈ Ico 0 (a n))
    (t : ℝ) (C : ∀ n, TournamentWorld n → ℕ) (hC : CountsModularTrimers C) :
    Tendsto (fun n => countTotalVariation
      (fun m => noisyTournamentPosterior κ a b t (tournamentCountEvent C m) n)
      (trimerPoissonMass t)) atTop (nhds 0) := by
  let N (n) := groupCriticalEpisodes ((1 - b n / a n) * κ n) t n
  let W (n) (w : TournamentWorld n) := positiveTournamentWeight (κ n) (a n) (b n) (N n) w
  have ha (n) := (hb n).1.trans_lt (hb n).2
  have hk (n) : κ n ∈ Icc (0 : ℝ) 1 := ⟨(hκ n).le, hu n⟩
  have hW (n w) : 0 ≤ W n w := by
    obtain ⟨hl, hr⟩ := tournament_score_mem_Ioc (hk n) w
    exact pow_nonneg (add_nonneg (mul_nonneg (ha n).le hl.le)
      (mul_nonneg (hb n).1 (sub_nonneg.mpr hr))) _
  exact tournament_count_tv_of_class_limits W hW
    (fun n => positive_tournament_mass_pos (hk n) (ha n) (hb n).1 n (N n)) t
    (noisy_tournament_poisson_limits κ a b hκ hu hb t).2.1 C hC

/-- Clean observations are the special case of perfect records. -/
theorem tournament_count_tv (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (t : ℝ) (C : ∀ n, TournamentWorld n → ℕ) (hC : CountsModularTrimers C) :
    Tendsto (fun n => countTotalVariation
      (fun m => eventPosterior κ t (tournamentCountEvent C m) n)
      (trimerPoissonMass t)) atTop (nhds 0) := by
  have he (P : ∀ n, TournamentWorld n → Prop) (n : ℕ) :
      eventPosterior κ t P n = noisyTournamentPosterior κ (fun _ => 1) (fun _ => 0) t P n := by
    simp only [eventPosterior, eventPartition, criticalPartition, tournamentPartition,
      tournamentWeight, noisyTournamentPosterior, positiveTournamentPosterior,
      positiveTournamentWeight, zero_div, sub_zero, one_mul, zero_mul, add_zero]
    exact div_div_div_cancel_right₀ (by positivity) _ _
  simp_rw [he]
  exact noisy_tournament_count_tv κ _ _ hκ hu (fun _ => ⟨le_rfl, zero_lt_one⟩) t C hC

/-- All directed triangles, including overlapping ones. -/
def tournamentTriangleCount (n : ℕ) (w : TournamentWorld n) : ℕ :=
  (directedTriangles (tournamentEdge w)).card

/-- Maximum cardinality of a family of vertex-disjoint directed triangles. -/
def tournamentTrianglePacking (n : ℕ) (w : TournamentWorld n) : ℕ :=
  ((directedTriangles (tournamentEdge w)).powerset.filter
    (fun S : Finset (Finset (Fin n)) => (S : Set (Finset (Fin n))).PairwiseDisjoint id)).sup Finset.card

/-- Count each distinct non-singleton strongly connected component once. -/
def tournamentNontrivialSCCs (n : ℕ) (w : TournamentWorld n) : ℕ :=
  ((Finset.univ.image (sccVertices (tournamentEdge w))).filter
    (fun T => 1 < T.card)).card

/-- Minimum number of vertices that must be removed to destroy all cycles. -/
def tournamentFeedbackNumber (n : ℕ) (w : TournamentWorld n) : ℕ :=
  sInf {k : ℕ | ∃ S, IsFeedbackVertexSet (tournamentEdge w) S ∧ S.card = k}

theorem triangle_count_on_modular : CountsModularTrimers tournamentTriangleCount :=
  fun _ _ _ h => h.2.1

theorem triangle_packing_on_modular : CountsModularTrimers tournamentTrianglePacking := by
  intro n m w hw
  let T := directedTriangles (tournamentEdge w)
  have hd : (T : Set (Finset (Fin n))).PairwiseDisjoint id :=
    fun S hS U hU hne => hw.2.2 S hS U hU hne
  rw [← hw.2.1, tournamentTrianglePacking]
  refine le_antisymm (Finset.sup_le ?_) ?_
  · intro S hs
    exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
  · exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hd⟩)

theorem nontrivial_scc_count_on_modular : CountsModularTrimers tournamentNontrivialSCCs := by
  intro n m w hw
  have he : (Finset.univ.image (sccVertices (tournamentEdge w))).filter (fun T => 1 < T.card) =
      directedTriangles (tournamentEdge w) := by
    ext T
    constructor
    · intro hT
      obtain ⟨himg, hsize⟩ := Finset.mem_filter.mp hT
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp himg
      exact ((modularTournament_no_giant_scc hw v).resolve_left (by omega)).2
    · intro hT
      have htri := mem_directedTriangles.mp hT
      have hsize := htri.1
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      have hsub : T ⊆ sccVertices (tournamentEdge w) v :=
        fun _ hu => mem_sccVertices.mpr (directedTriangle_vertices_sameSCC htri hv hu)
      have hle : (sccVertices (tournamentEdge w) v).card ≤ T.card := by
        rcases modularTournament_no_giant_scc hw v with h | ⟨h, _⟩ <;> omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨v, Finset.mem_univ _, (Finset.eq_of_subset_of_card_le hsub hle).symm⟩, by omega⟩
  rw [tournamentNontrivialSCCs, he, hw.2.1]

theorem feedback_number_on_modular : CountsModularTrimers tournamentFeedbackNumber := by
  intro n m w hw
  let A := {k : ℕ | ∃ S, IsFeedbackVertexSet (tournamentEdge w) S ∧ S.card = k}
  obtain ⟨hm, hmin⟩ := modularTournament_exact_fvs hw
  have hmem : m ∈ A := hm
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem (show A.Nonempty from ⟨m, hmem⟩)
  exact le_antisymm (Nat.sInf_le hmem) ((hmin S hS).trans_eq hcard)

/-- The actual total triangle count has a Poisson law in total variation. -/
theorem tournament_triangle_count_tv (κ : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (t : ℝ) :
    Tendsto (fun n => countTotalVariation
      (fun m => eventPosterior κ t (tournamentCountEvent tournamentTriangleCount m) n)
      (trimerPoissonMass t)) atTop (nhds 0) :=
  tournament_count_tv κ hκ hu t _ triangle_count_on_modular

/-- The same total count limit holds for actual fallible positive records. -/
theorem noisy_tournament_triangle_count_tv (κ a b : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (hb : ∀ n, b n ∈ Ico 0 (a n)) (t : ℝ) :
    Tendsto (fun n => countTotalVariation
      (fun m => noisyTournamentPosterior κ a b t (tournamentCountEvent tournamentTriangleCount m) n)
      (trimerPoissonMass t)) atTop (nhds 0) :=
  noisy_tournament_count_tv κ a b hκ hu hb t _ triangle_count_on_modular

/-- Each distinct strongly connected component of cardinality three is counted
once, even in tournaments with larger components. -/
def tournamentTrimerCount (n : ℕ) (w : TournamentWorld n) : ℕ :=
  ((Finset.univ.image (sccVertices (tournamentEdge w))).filter
    (fun T => T.card = 3)).card

theorem trimer_count_on_modular : CountsModularTrimers tournamentTrimerCount := by
  intro n m w hw
  have he : tournamentTrimerCount n w = tournamentNontrivialSCCs n w := by
    unfold tournamentTrimerCount tournamentNontrivialSCCs
    congr 1
    refine Finset.filter_congr fun T hT => ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
    rcases modularTournament_no_giant_scc hw v with h | ⟨h, _⟩ <;> omega
  exact he.trans (nontrivial_scc_count_on_modular n m w hw)

/-- On all tournaments, the number of three-vertex SCCs converges in total
variation to a Poisson law of mean exp(-t)/3. -/
theorem tournament_trimer_count_tv (κ : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (t : ℝ) :
    Tendsto (fun n => countTotalVariation
      (fun m => eventPosterior κ t (tournamentCountEvent tournamentTrimerCount m) n)
      (trimerPoissonMass t)) atTop (nhds 0) :=
  tournament_count_tv κ hκ hu t _ trimer_count_on_modular

theorem noisy_tournament_trimer_count_tv (κ a b : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (hb : ∀ n, b n ∈ Ico 0 (a n)) (t : ℝ) :
    Tendsto (fun n => countTotalVariation
      (fun m => noisyTournamentPosterior κ a b t (tournamentCountEvent tournamentTrimerCount m) n)
      (trimerPoissonMass t)) atTop (nhds 0) :=
  noisy_tournament_count_tv κ a b hκ hu hb t _ trimer_count_on_modular

end

end TongWorld.TemporalSelection
