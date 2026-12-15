import TongWorld.TournamentWindow
import TongWorld.ModularEnumeration

/-!
# Critical event probabilities in the labelled ensemble

The modular classes, their union and the acyclic class are actual subsets
of the finite tournament sample space. Parent choices always use the full
ambient size. Neither independence of SCCs under the posterior nor an
asymptotic estimate for the count of modular worlds is assumed.
-/

namespace TongWorld.TemporalSelection
open Filter
open scoped Classical
noncomputable section

def modularClass (m n : ℕ) (w : TournamentWorld n) : Prop :=
  ModularTournament (tournamentEdge w) m

def modularEvent (n : ℕ) (w : TournamentWorld n) : Prop := ∃ m, modularClass m n w

def acyclicEvent (n : ℕ) (w : TournamentWorld n) : Prop := DAG (tournamentEdge w)

def eventPartition (κ : ℕ → ℝ) (t : ℝ) (P : ∀ n, TournamentWorld n → Prop) (n : ℕ) : ℝ :=
  (∑ w ∈ Finset.univ.filter (P n),
    tournamentWeight n (groupCriticalEpisodes (κ n) t n) (κ n) n w) / n.factorial

def eventPosterior (κ : ℕ → ℝ) (t : ℝ) (P : ∀ n, TournamentWorld n → Prop) (n : ℕ) : ℝ :=
  eventPartition κ t P n / criticalPartition κ t n

theorem acyclicEvent_eq : acyclicEvent = modularClass 0 := by
  funext n w
  apply propext
  rw [acyclicEvent, tournament_dag_iff_no_triangles w.property]
  constructor
  · intro h
    exact ⟨w.property, Finset.card_eq_zero.mpr h, by simp [h]⟩
  · exact fun h => Finset.card_eq_zero.mp h.2.1

theorem modular_size {m n : ℕ} {w : TournamentWorld n} (h : modularClass m n w) :
    m ≤ n / 3 := by
  let T := directedTriangles (tournamentEdge w)
  have hd : (T : Set (Finset (Fin n))).PairwiseDisjoint id :=
    fun S hS U hU hne => h.2.2 S hS U hU hne
  have hc := Finset.card_le_univ (T.biUnion id)
  rw [Finset.card_biUnion hd, Fintype.card_fin] at hc
  simp only [id_eq] at hc
  rw [Finset.sum_congr rfl (g := fun _ => 3) (fun _ hT => (mem_directedTriangles.mp hT).1),
    Finset.sum_const, nsmul_eq_mul, show T.card = m from h.2.1] at hc
  change m * 3 ≤ n at hc
  omega

theorem modular_partition_split (κ : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    eventPartition κ t modularEvent n =
      ∑ m ∈ Finset.range (n / 3 + 1), eventPartition κ t (modularClass m) n := by
  unfold eventPartition
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s := Finset.range (n / 3 + 1))]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : modularEvent n w
  · obtain ⟨m, hm⟩ := hw
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_of_le (modular_size hm))),
      if_pos (show modularEvent n w from ⟨m,hm⟩), if_pos hm]
    intro k _ hne
    exact if_neg (fun hk => hne (hk.2.1.symm.trans hm.2.1))
  · rw [if_neg hw]
    exact (Finset.sum_eq_zero fun k _ => if_neg (fun hk => hw ⟨k,hk⟩)).symm

theorem modularClass_partition (κ : ℕ → ℝ) (t : ℝ) (m n : ℕ) :
    eventPartition κ t (modularClass m) n =
      ((n - 2*m).choose m : ℝ) * groupCriticalTrimerFugacity (κ n) t n ^ m := by
  let N := groupCriticalEpisodes (κ n) t n
  exact weighted_modular_enumeration (n := n) (tournamentWeight n N (κ n))
    (groupCriticalTrimerFugacity (κ n) t n)
    (by simpa [tournamentPartition] using tournamentPartition_empty n N (κ n))
    (fun hn => strongWeight_one hn N (κ n)) (fun hn => strongWeight_three hn N (κ n))
    (fun _ _ hkn _ _ e u v => tournamentWeight_join hkn N (κ n) e u v) m

theorem modularEvent_partition (κ : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    eventPartition κ t modularEvent n = hardTrimerZ (groupCriticalTrimerFugacity (κ n) t n) n := by
  rw [modular_partition_split, hardTrimerZ]
  exact Finset.sum_congr rfl fun m _ => modularClass_partition κ t m n

theorem modularClass_limit (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (t : ℝ) (m : ℕ) :
    Tendsto (eventPartition κ t (modularClass m)) atTop
      (nhds ((Real.exp (-t) / 3) ^ m / (m.factorial : ℝ))) :=
  (hardTrimer_coefficient_poisson_limit m (z := fun n => groupCriticalTrimerFugacity (κ n) t n)
    (group_fugacity_limit_varying κ hκ hu t)).congr fun n => (modularClass_partition κ t m n).symm

theorem modularEvent_limit (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (t : ℝ) :
    Tendsto (eventPartition κ t modularEvent) atTop (nhds (Real.exp (Real.exp (-t) / 3))) := by
  have h := full_tournament_partition_limits κ hκ hu t
  have hp := criticalPartition_limit κ hκ hu t
  have ht := h.1.mul hp
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [hp.eventually (lt_mem_nhds (Real.exp_pos _))] with n hn
  rw [modularEvent_partition, div_mul_cancel₀ _ (ne_of_gt hn)]

theorem tournament_posterior_limits (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (t : ℝ) :
    Tendsto (eventPosterior κ t modularEvent) atTop (nhds 1) ∧
    (∀ m : ℕ, Tendsto (eventPosterior κ t (modularClass m)) atTop
      (nhds (Real.exp (-(Real.exp (-t) / 3)) * (Real.exp (-t) / 3)^m / (m.factorial : ℝ)))) ∧
    Tendsto (eventPosterior κ t acyclicEvent) atTop (nhds (Real.exp (-(Real.exp (-t) / 3)))) := by
  obtain ⟨h, hc, hd⟩ := full_tournament_partition_limits κ hκ hu t
  refine ⟨h.congr fun n => ?_, fun m => (hc m).congr fun n => ?_, hd.congr fun n => ?_⟩
  · rw [eventPosterior, modularEvent_partition]
  · rw [eventPosterior, modularClass_partition]
  · simp [eventPosterior, acyclicEvent_eq, modularClass_partition]

end
end TongWorld.TemporalSelection
