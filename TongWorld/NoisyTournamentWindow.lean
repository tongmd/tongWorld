import TongWorld.TournamentPosterior
import TongWorld.FallibleRecords

/-! # Critical tournament posteriors from fallible positive records

The numerator and denominator below are likelihood sums over labelled tournament
worlds. The event limits follow by comparing their unnormalized sums at nearby
clean offsets. Neither a lower bound on the record contrast nor convergence of
the penalty sequence is needed.
-/

namespace TongWorld.TemporalSelection

open Filter Set
open scoped Classical BigOperators
noncomputable section

/-- Probability of N positive records for this tournament under independent
trials, with recording probabilities a on success and b on failure. -/
def positiveTournamentWeight {n : ℕ} (κ a b : ℝ) (N : ℕ) (w : TournamentWorld n) : ℝ :=
  (a * ambientAlphaScore n κ (tournamentEdge w) +
    b * (1 - ambientAlphaScore n κ (tournamentEdge w))) ^ N

/-- Posterior event probability under the uniform labelled tournament prior. -/
def positiveTournamentPosterior {n : ℕ} (κ a b : ℝ) (N : ℕ)
    (P : TournamentWorld n → Prop) : ℝ :=
  (∑ w ∈ Finset.univ.filter P, positiveTournamentWeight κ a b N w) /
    ∑ w : TournamentWorld n, positiveTournamentWeight κ a b N w

def noisyTournamentPosterior (κ a b : ℕ → ℝ) (t : ℝ)
    (P : ∀ n, TournamentWorld n → Prop) (n : ℕ) : ℝ :=
  positiveTournamentPosterior (κ n) (a n) (b n)
    (groupCriticalEpisodes ((1 - b n / a n) * κ n) t n) (P n)

/-- The identity parent has no active cycles in a loopless tournament, so the
ambient score stays positive even at the maximal penalty. -/
theorem tournament_score_mem_Ioc {κ : ℝ} (hk : κ ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (w : TournamentWorld n) :
    ambientAlphaScore n κ (tournamentEdge w) ∈ Ioc (0 : ℝ) 1 := by
  letI : Nonempty (Fin n → Fin n) := ⟨id⟩
  have hmass (p : Fin n → Fin n) : 0 < ambientParentMass n n p := by
    unfold ambientParentMass
    exact inv_pos.mpr (by exact_mod_cast (Fintype.card_pos (α := Fin n → Fin n)))
  have hsum : ∑ p : Fin n → Fin n, ambientParentMass n n p = 1 := by
    simp only [ambientParentMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := Fin n → Fin n)))
  have hid : activeCycleCount (tournamentEdge w) (ambientParent (id : Fin n → Fin n)) = 0 := by
    have he : ambientParent (id : Fin n → Fin n) = id := by
      funext v
      exact dif_pos v.isLt
    rw [he]
    let C := parentCycleCover (tournamentEdge w) id
    letI := C.finiteIndex
    change Fintype.card C.Index = 0
    refine Fintype.card_eq_zero_iff.mpr ⟨fun i => ?_⟩
    obtain ⟨hedge, hsame⟩ := C.wrap i
    change C.vertices ⟨i, 0⟩ = _ at hsame
    rw [hsame] at hedge
    exact w.property.1 _ hedge
  rw [ambientAlphaScore_as_mean]
  constructor
  · refine Finset.sum_pos' (fun p _ => mul_nonneg (hmass p).le
      (pow_nonneg (sub_nonneg.mpr hk.2) _)) ⟨id, Finset.mem_univ _, ?_⟩
    rw [hid, pow_zero, mul_one]
    exact hmass _
  · exact le_trans (Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (hmass p).le
      (pow_le_one₀ (sub_nonneg.mpr hk.2) (sub_le_self _ hk.1))) hsum.le

/-- Conditioning is defined for every finite size and count. -/
theorem positive_tournament_mass_pos {κ a b : ℝ} (hk : κ ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 ≤ b) (n N : ℕ) :
    0 < ∑ w : TournamentWorld n, positiveTournamentWeight κ a b N w := by
  refine Finset.sum_pos (fun w _ => ?_) Finset.univ_nonempty
  obtain ⟨hpos, hu⟩ := tournament_score_mem_Ioc hk w
  exact pow_pos (add_pos_of_pos_of_nonneg (mul_pos ha hpos) (mul_nonneg hb (sub_nonneg.mpr hu))) _

/-- An uninformative record leaves the uniform prior on labelled worlds unchanged. -/
theorem positive_tournament_equal_record_prior {a : ℝ} (ha : 0 < a)
    (κ : ℝ) (N : ℕ) {n : ℕ} (P : TournamentWorld n → Prop) :
    positiveTournamentPosterior κ a a N P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (TournamentWorld n) : ℝ) := by
  have he (x : ℝ) : a * x + a * (1 - x) = a := by ring
  simp only [positiveTournamentPosterior, positiveTournamentWeight, he,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_mul_right _ _ (pow_ne_zero N ha.ne')

private theorem tournament_prior_bound (n : ℕ) :
    (∑ _ : TournamentWorld n, (1 : ℝ) / n.factorial) ≤ Real.exp ((n : ℝ)^2) := by
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast (Nat.factorial_pos n)
  calc
    _ = (Fintype.card (TournamentWorld n) : ℝ) * (1 / n.factorial) := by simp
    _ ≤ (Fintype.card (TournamentWorld n) : ℝ) :=
      mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le zero_lt_one hf |>.trans
        (by norm_num))
    _ ≤ 2 ^ (n * n) := by exact_mod_cast card_tournamentWorld_le n
    _ ≤ Real.exp 1 ^ (n * n) := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul]; simp [pow_two]

/-- A bounded test can see all labels and all positions in the tournament. -/
def weightedObservation (κ : ℕ → ℝ) (t : ℝ)
    (H : ∀ n, TournamentWorld n → ℝ) (n : ℕ) : ℝ :=
  (∑ w, H n w * tournamentWeight n (groupCriticalEpisodes (κ n) t n) (κ n) n w) /
    n.factorial

def noisyObservation (κ a b : ℕ → ℝ) (t : ℝ)
    (H : ∀ n, TournamentWorld n → ℝ) (n : ℕ) : ℝ :=
  let N := groupCriticalEpisodes ((1 - b n / a n) * κ n) t n
  (∑ w, H n w * positiveTournamentWeight (κ n) (a n) (b n) N w) /
    ∑ w : TournamentWorld n, positiveTournamentWeight (κ n) (a n) (b n) N w

/-- Transfer a bounded observable with a continuous limiting partition
function to the actual positive-record experiment. -/
theorem noisy_tournament_observation_limit (κ a b : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (hb : ∀ n, b n ∈ Ico 0 (a n))
    (H : ∀ n, TournamentWorld n → ℝ) (hH : ∀ n w, H n w ∈ Icc (0:ℝ) 1)
    {Y : ℝ → ℝ} (hY : Continuous Y)
    (hclass : ∀ t, Tendsto (weightedObservation κ t H) atTop (nhds (Y t))) (t : ℝ) :
    Tendsto (noisyObservation κ a b t H) atTop
      (nhds (Y t / Real.exp (Real.exp (-t) / 3))) := by
  let F (n) (w : TournamentWorld n) := ambientAlphaScore n (κ n) (tournamentEdge w)
  let W (n) (_ : TournamentWorld n) := (1 : ℝ) / n.factorial
  let V (n) (w : TournamentWorld n) := H n w * W n w
  let Z (s : ℝ) := Real.exp (Real.exp (-s) / 3)
  have hV (n w) : V n w ∈ Icc 0 (W n w) := by
    have hnn : 0 ≤ W n w := by dsimp [W]; positivity
    exact ⟨mul_nonneg (hH n w).1 hnn, mul_le_of_le_one_left hnn (hH n w).2⟩
  have hF (n w) : F n w ∈ Icc 0 1 := by
    obtain ⟨hpos, hle⟩ := tournament_score_mem_Ioc ⟨(hκ n).le, hu n⟩ w
    exact ⟨hpos.le, hle⟩
  have hc (s : ℝ) : Tendsto (fun n => ∑ w, V n w * F n w ^ groupCriticalEpisodes (κ n) s n)
      atTop (nhds (Y s)) := by
    refine (hclass s).congr fun n => ?_
    simp only [weightedObservation, tournamentWeight, F, V, W, Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have ht (s : ℝ) : Tendsto (fun n => ∑ w, W n w * F n w ^ groupCriticalEpisodes (κ n) s n)
      atTop (nhds (Z s)) := by
    refine (criticalPartition_limit κ hκ hu s).congr fun n => ?_
    simp only [criticalPartition, tournamentPartition, tournamentWeight, F, W, ← Finset.mul_sum]
    rw [one_div, div_eq_mul_inv, mul_comm]
  have hZ : Continuous Z := by unfold Z; fun_prop
  have h := fallible_record_posterior_limit hV tournament_prior_bound hF
    (fun n => ⟨hκ n, hu n⟩) hb hY hZ hc ht t (Real.exp_pos _)
  refine h.congr fun n => ?_
  simp only [noisyObservation, positiveTournamentWeight, V, W]
  rw [show (∑ w, H n w * (1 / (n.factorial : ℝ)) *
      (a n * F n w + b n * (1 - F n w)) ^
        groupCriticalEpisodes ((1 - b n / a n) * κ n) t n) =
      (1 / (n.factorial : ℝ)) * ∑ w, H n w *
        (a n * F n w + b n * (1 - F n w)) ^
          groupCriticalEpisodes ((1 - b n / a n) * κ n) t n by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (by positivity : (1 : ℝ) / n.factorial ≠ 0)]

/-- Any event whose clean class partition has a continuous limit can be
conditioned on genuine positive records. The total clean limit is derived
from the critical window theorem on the full tournament sample space. -/
theorem noisy_tournament_event_limit (κ a b : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (hb : ∀ n, b n ∈ Ico 0 (a n))
    (P : ∀ n, TournamentWorld n → Prop) {Y : ℝ → ℝ} (hY : Continuous Y)
    (hclass : ∀ t, Tendsto (eventPartition κ t P) atTop (nhds (Y t))) (t : ℝ) :
    Tendsto (noisyTournamentPosterior κ a b t P) atTop
      (nhds (Y t / Real.exp (Real.exp (-t) / 3))) := by
  let H (n) (w : TournamentWorld n) := if P n w then (1:ℝ) else 0
  have hH (n w) : H n w ∈ Icc (0:ℝ) 1 := by
    unfold H
    split_ifs <;> simp
  have hobs (s : ℝ) : weightedObservation κ s H = eventPartition κ s P := by
    funext n
    simp [weightedObservation, H, eventPartition, Finset.sum_filter]
  have h := noisy_tournament_observation_limit κ a b hκ hu hb H hH hY
    (fun s => hobs s ▸ hclass s) t
  refine h.congr fun n => ?_
  simp [noisyObservation, noisyTournamentPosterior, positiveTournamentPosterior,
    H, Finset.sum_filter]

/-- Fallible observations preserve the modular mass, each fixed trimer class,
and the acyclic mass at the contrast-adjusted episode count. -/
theorem noisy_tournament_poisson_limits (κ a b : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (hb : ∀ n, b n ∈ Ico 0 (a n))
    (t : ℝ) :
    Tendsto (noisyTournamentPosterior κ a b t modularEvent) atTop (nhds 1) ∧
    (∀ m, Tendsto (noisyTournamentPosterior κ a b t (modularClass m)) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)) * (Real.exp (-t) / 3)^m / (m.factorial : ℝ)))) ∧
    Tendsto (noisyTournamentPosterior κ a b t acyclicEvent) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)))) := by
  have hm (m : ℕ) : Tendsto (noisyTournamentPosterior κ a b t (modularClass m)) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)) * (Real.exp (-t) / 3)^m / (m.factorial : ℝ))) := by
    have h := noisy_tournament_event_limit κ a b hκ hu hb (modularClass m)
      (Y := fun s => (Real.exp (-s) / 3)^m / (m.factorial : ℝ))
      (by fun_prop) (fun s => modularClass_limit κ hκ hu s m) t
    convert h using 2
    rw [Real.exp_neg (Real.exp (-t) / 3)]
    ring
  refine ⟨?_, hm, ?_⟩
  · have h := noisy_tournament_event_limit κ a b hκ hu hb modularEvent
      (Y := fun s => Real.exp (Real.exp (-s) / 3))
      (by fun_prop) (modularEvent_limit κ hκ hu) t
    simpa only [div_self (Real.exp_pos _).ne'] using h
  · rw [acyclicEvent_eq]
    simpa using hm 0

end

end TongWorld.TemporalSelection
