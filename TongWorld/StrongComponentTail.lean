import TongWorld.UnifiedCriticalWindow

/-!
# Suppression of large strong components in the ambient tournament law

Apply the triangle bound to the entire triangle set. Its size never exceeds
n^3 / 6, so one uniform exponent works from size four onward. The ordered
edge set together with a sorting permutation encodes a labelled orientation
injectively. This avoids any division by an assumed orbit size.
-/

namespace TongWorld.TemporalSelection
open Filter
open scoped Classical
noncomputable section

/-- Labelled strong tournaments, without a choice of representatives. -/
def strongWorlds (s : ℕ) : Finset (TournamentWorld s) :=
  Finset.univ.filter fun w => ∀ i j, SameSCC (tournamentEdge w) i j

/-- The normalized weight includes the ambient parent space of size n. -/
def strongWeight (n N : ℕ) (κ : ℝ) (s : ℕ) : ℝ :=
  (∑ w ∈ strongWorlds s, ambientAlphaScore n κ (tournamentEdge w) ^ N) / s.factorial

def largeWeight (n N : ℕ) (κ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 3 n, strongWeight n N κ (k + 1)

theorem ambient_score_nonnegative {s n : ℕ} {κ : ℝ} (hκ : κ ≤ 1)
    (E : Fin s → Fin s → Prop) : 0 ≤ ambientAlphaScore n κ E := by
  unfold ambientAlphaScore
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hκ) _)

theorem strongWeight_nonnegative {κ : ℝ} (hκ : κ ≤ 1) (n N s : ℕ) :
    0 ≤ strongWeight n N κ s := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    pow_nonneg (ambient_score_nonnegative hκ _) _) (by positivity)

theorem largeWeight_nonnegative {κ : ℝ} (hκ : κ ≤ 1) (n N : ℕ) :
    0 ≤ largeWeight n N κ :=
  Finset.sum_nonneg fun _ _ => strongWeight_nonnegative hκ _ _ _

/-- No cutoff on the number of triangles is needed. -/
theorem all_triangles_score {s n : ℕ} (hn : 0 < n) (hs : s ≤ n)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    {E : Fin s → Fin s → Prop} (hE : IsTournament E) :
    ambientAlphaScore n κ E ≤
      1 - (11 / 12) * ((directedTriangles E).card : ℝ) * (κ / (n : ℝ)^3) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (ambientAlphaScore_triangle_bonferroni_bound hs hκ hκ₁ hE
    (directedTriangles E) (Finset.Subset.refl _)).trans ?_
  let c : ℝ := (directedTriangles E).card
  have hc : 0 ≤ c := by unfold c; positivity
  have hcn : c ≤ (n : ℝ) ^ 3 / 6 := by
    have h := Nat.choose_le_pow_div (α := ℝ) 3 s
    norm_num [Nat.factorial] at h
    have h' : (directedTriangles E).card ≤ s.choose 3 := by
      rw [tournament_triangle_count_score_formula hE]
      exact Nat.sub_le _ _
    refine (show c ≤ (s.choose 3 : ℝ) by unfold c; exact_mod_cast h').trans (h.trans ?_)
    gcongr
  apply sub_le_sub_left
  change 11 / 12 * c * (κ / (n : ℝ)^3) ≤ κ * (c / (n : ℝ)^3 - c * (c - 1) / 2 / (n : ℝ)^6)
  rw [show 11 / 12 * c * (κ / (n : ℝ)^3) = κ * (11 / 12 * c / (n : ℝ)^3) by ring]
  apply mul_le_mul_of_nonneg_left _ hκ
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hm : 0 ≤ c * ((n : ℝ)^3 / 6 - c) := mul_nonneg hc (sub_nonneg.mpr hcn)
  nlinarith only [mul_nonneg hm (pow_nonneg hpos.le 6),
    mul_nonneg hc (pow_nonneg hpos.le 6)]

/-- Span weight for one labelled orientation. -/
theorem score_pow_span {s n : ℕ} (hn : 0 < n) (hs : s ≤ n) (N : ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    {E : Fin s → Fin s → Prop} (hE : IsTournament E) (π : Equiv.Perm (Fin s))
    (hπ : Monotone (fun i => outdeg E (π i))) :
    ambientAlphaScore n κ E ^ N ≤
      Real.exp (-(11 / 24) * (N : ℝ) * (κ / (n : ℝ)^3)) ^ backSpan E π := by
  let x := κ / (n : ℝ)^3
  let y := -(11 / 12) * ((directedTriangles E).card : ℝ) * x
  have h : ambientAlphaScore n κ E ≤ Real.exp y := by
    refine (all_triangles_score hn hs hκ hκ₁ hE).trans (le_trans ?_ (Real.add_one_le_exp y))
    dsimp [y, x]; linarith
  refine (pow_le_pow_left₀ (ambient_score_nonnegative hκ₁ _) h N).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  have hb : (backSpan E π : ℝ) ≤ 2 * ((directedTriangles E).card : ℝ) := by
    exact_mod_cast landau_span_le_two_triangles hE π hπ
  have hx : 0 ≤ x := by unfold x; positivity
  change (N : ℝ) * y ≤ (backSpan E π : ℝ) * (-(11 / 24) * (N : ℝ) * x)
  unfold y
  nlinarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hx)]

private def sortedEncoding {s : ℕ} (w : TournamentWorld s) :
    Equiv.Perm (Fin s) × Finset (UpperPair s) :=
  let π := (score_sort_exists (tournamentEdge w)).choose
  (π, scoreBackEdges (tournamentEdge w) π)

private theorem sortedEncoding_injective (s : ℕ) :
    Function.Injective (sortedEncoding (s := s)) := by
  intro a b hab
  obtain ⟨he, hf⟩ := Prod.mk.inj hab
  let π := (score_sort_exists (tournamentEdge b)).choose
  rw [he] at hf
  have same (i j : Fin s) (hij : i < j) :
      tournamentEdge a (π i) (π j) ↔ tournamentEdge b (π i) (π j) := by
    let p : UpperPair s := ⟨(i,j),hij⟩
    have h := congrArg (fun T : Finset (UpperPair s) => p ∈ T) hf
    simpa [scoreBackEdges, p, π] using Iff.of_eq h
  apply Subtype.ext
  funext u v
  obtain ⟨i, rfl⟩ := π.surjective u
  obtain ⟨j, rfl⟩ := π.surjective v
  apply Bool.eq_iff_iff.mpr
  rcases lt_trichotomy i j with h | h | h
  · exact same i j h
  · subst j
    exact iff_of_false (a.property.1 _) (b.property.1 _)
  · have hne := π.injective.ne h.ne'
    have ha := a.property.2.2 _ _ hne
    have hb := b.property.2.2 _ _ hne
    exact ⟨fun e => hb.resolve_right fun e' => a.property.2.1 _ _ e ((same _ _ h).mpr e'),
      fun e => ha.resolve_right fun e' => b.property.2.1 _ _ e ((same _ _ h).mp e')⟩


/-- The factorial cancels even if the sorting order has ties. -/
theorem strongWeight_span_bound {s n N : ℕ} (hn : 0 < n) (hs : s ≤ n)
    {κ q : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hdecay : Real.exp (-(11 / 24) * (N : ℝ) * (κ / (n : ℝ)^3)) ≤ q)
    (hq : 2 * q ≤ 1) :
    strongWeight n N κ s ≤ (2 * q) ^ (s - 1) * Real.exp s := by
  classical
  let T := (Finset.univ : Finset (UpperPair s)).powerset.filter (fun B => s - 1 ≤ spanSum B)
  let P := (Finset.univ : Finset (Equiv.Perm (Fin s))) ×ˢ T
  let f (p : Equiv.Perm (Fin s) × Finset (UpperPair s)) := q ^ spanSum p.2
  have hq0 := (Real.exp_pos _).le.trans hdecay
  have hsub : (strongWorlds s).image sortedEncoding ⊆ P := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      strongly_connected_backSpan_ge _ (Finset.mem_filter.mp hw).2⟩⟩
  unfold strongWeight
  apply (div_le_iff₀ (by positivity : 0 < (s.factorial : ℝ))).mpr
  calc
    _ ≤ ∑ w ∈ strongWorlds s, f (sortedEncoding w) := by
      apply Finset.sum_le_sum
      intro w _
      have hp := (score_sort_exists (tournamentEdge w)).choose_spec
      exact (score_pow_span hn hs N hκ hκ₁ w.property _ hp).trans
        (pow_le_pow_left₀ (Real.exp_pos _).le hdecay _)
    _ = ∑ p ∈ (strongWorlds s).image sortedEncoding, f p :=
      (Finset.sum_image (fun _ _ _ _ h => sortedEncoding_injective s h)).symm
    _ ≤ ∑ p ∈ P, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _
    _ = (∑ B ∈ T, q ^ spanSum B) * (s.factorial : ℝ) := by
      simp only [P, Finset.sum_product, f, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (span_tail_chernoff_bound s hq0 hq) (by positivity)

/-- Finite estimate, uniform over all component sizes. -/
theorem largeWeight_geometric_bound {n N : ℕ} (hn : 0 < n)
    {κ q : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hdecay : Real.exp (-(11 / 24) * (N : ℝ) * (κ / (n : ℝ)^3)) ≤ q)
    (hq : 2 * q * Real.exp 1 < 1) :
    largeWeight n N κ ≤ Real.exp 1 * ((2 * q * Real.exp 1)^3 / (1 - 2 * q * Real.exp 1)) := by
  have hq0 := (Real.exp_pos _).le.trans hdecay
  have hq' : 2 * q ≤ 1 := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * q) h1).trans hq.le
  unfold largeWeight
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (geom_sum_Ico_le_of_lt_one (m := 3) (n := n) (by positivity) hq) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  refine (strongWeight_span_bound hn (Finset.mem_Ico.mp hk).2 hκ hκ₁ hdecay hq').trans ?_
  rw [Nat.cast_succ, Real.exp_add, mul_pow (2 * q), ← Real.exp_nat_mul]
  simp only [Nat.succ_sub_one, mul_one]
  exact le_of_eq (by ring)


private def spanRate (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(11/24) * (Real.log n + t - 1))

private theorem rate_le {n : ℕ} (hn : 0 < n) {κ : ℝ} (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (t : ℝ) :
    Real.exp (-(11 / 24) * (groupCriticalEpisodes κ t n : ℝ) * (κ / (n : ℝ)^3)) ≤
      spanRate t n := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hp : κ / (n : ℝ)^3 ≤ 1 := (div_le_one (by positivity)).mpr
    (hκ₁.trans (one_le_pow₀ hn1))
  have h := mul_le_mul_of_nonneg_right
    (Nat.lt_floor_add_one ((n : ℝ)^3 / κ * (Real.log n + t))).le
    (by positivity : 0 ≤ κ / (n : ℝ)^3)
  rw [show (n : ℝ)^3 / κ * (Real.log n + t) * (κ / (n : ℝ)^3) = Real.log n + t by
    field_simp] at h
  unfold spanRate groupCriticalEpisodes
  apply Real.exp_le_exp.mpr
  linarith

private theorem rate_tends_zero (t : ℝ) :
    Tendsto (spanRate t) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (spanRate t n)^3) atTop (nhds 0) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun n : ℕ => Real.log n) atTop atTop at hl
  have shifts (a b : ℝ) (ha : 0 < a) :
      Tendsto (fun n : ℕ => a * Real.log n + b) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [hl.eventually (eventually_ge_atTop ((c-b) / a))] with n hn
    exact sub_le_iff_le_add.mp (by simpa only [mul_comm] using (div_le_iff₀ ha).mp hn)
  constructor
  · apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (shifts (11/24) (11/24 * (t-1)) (by norm_num))).congr
    intro n
    simp only [spanRate, Function.comp_apply]
    congr 1
    ring
  · have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (shifts (3/8) (11/8 * (t-1)) (by norm_num))
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [Function.comp_apply, spanRate]
    rw [← Real.exp_nat_mul, ← Real.exp_log hn0, ← Real.exp_add, Real.log_exp]
    congr 1
    push_cast
    ring

/-- Uniform suppression even if the penalty varies with n and tends to zero.
The floor is taken at the exact penalty. -/
theorem largeWeight_vanishes (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * largeWeight n (groupCriticalEpisodes (κ n) t n) (κ n))
      atTop (nhds 0) := by
  obtain ⟨hq, hc⟩ := rate_tends_zero t
  let r (n : ℕ) := 2 * spanRate t n * Real.exp 1
  have hr : Tendsto r atTop (nhds 0) := by
    simpa [r] using (hq.const_mul 2).mul_const (Real.exp 1)
  have hnr : Tendsto (fun n : ℕ => (n : ℝ) * r n ^ 3) atTop (nhds 0) := by
    have h := hc.mul_const ((2 * Real.exp 1)^3)
    rw [zero_mul] at h
    exact h.congr fun n => by dsimp [r]; ring
  have hlim : Tendsto (fun n : ℕ => Real.exp 1 * ((n : ℝ) * r n ^ 3 / (1 - r n)))
      atTop (nhds 0) := by
    simpa using (hnr.div (tendsto_const_nhds (x := (1:ℝ)) |>.sub hr)
      (by norm_num : (1:ℝ) - 0 ≠ 0)).const_mul (Real.exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _)
      (largeWeight_nonnegative (hu n) _ _)) ?_
  filter_upwards [eventually_ge_atTop 1, hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with n hn hrn
  refine (mul_le_mul_of_nonneg_left (largeWeight_geometric_bound hn (hκ n).le (hu n)
    (rate_le hn (hκ n) (hu n) t) hrn) (Nat.cast_nonneg n)).trans ?_
  exact le_of_eq (by dsimp [r]; ring)

end
end TongWorld.TemporalSelection
