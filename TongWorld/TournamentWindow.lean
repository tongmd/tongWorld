import TongWorld.ParentFactorization
import TongWorld.SourceDecomposition
import TongWorld.SmallComponents
import TongWorld.RenewalTransfer

/-!
# Critical window for the actual labelled tournament partition function

All parents have n choices even in smaller source components. The penalty
can vary arbitrarily in (0,1]. Only entries with 0 ≤ k ≤ n are used.
-/
namespace TongWorld.TemporalSelection

open Filter
open scoped Classical
noncomputable section

def tournamentWeight (n N : ℕ) (κ : ℝ) (k : ℕ) (w : TournamentWorld k) : ℝ :=
  ambientAlphaScore n κ (tournamentEdge w) ^ N

def tournamentPartition (n N : ℕ) (κ : ℝ) (k : ℕ) : ℝ :=
  (∑ w, tournamentWeight n N κ k w) / k.factorial

theorem tournamentWeight_join {s r k n : ℕ} (hkn : k ≤ n) (N : ℕ) (κ : ℝ)
    (e : Fin s ⊕ Fin r ≃ Fin k) (u : TournamentWorld s) (v : TournamentWorld r) :
    tournamentWeight n N κ k (sourceJoin e u v) =
      tournamentWeight n N κ s u * tournamentWeight n N κ r v := by
  unfold tournamentWeight
  rw [ambient_score_factor (E := tournamentEdge (sourceJoin e u v)) e hkn u.property v.property
    (fun i j => sourceJoin_edge e u v (.inl i) (.inl j))
    (fun i j => sourceJoin_edge e u v (.inr i) (.inr j))
    (fun i j h => (sourceJoin_edge e u v (.inr i) (.inl j)).mp h), mul_pow]

theorem tournamentPartition_empty (n N : ℕ) (κ : ℝ) :
    tournamentPartition n N κ 0 = 1 := by
  have hempty (p : Fin 0 → Fin n) (w : TournamentWorld 0) :
      activeCycleCount (tournamentEdge w) (ambientParent p) = 0 := by
    rw [small_count_indicator (by decide) w.property, if_neg]
    intro h
    have hx := h.1
    rw [Finset.card_univ, Fintype.card_fin] at hx
    contradiction
  simp [tournamentPartition, tournamentWeight, ambientAlphaScore, hempty,
    Fintype.card_fun, card_tournamentWorld]

theorem tournamentPartition_recurrence {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : ℕ) (κ : ℝ) :
    tournamentPartition n N κ k = ∑ s ∈ Finset.Icc 1 k,
      strongWeight n N κ s * tournamentPartition n N κ (k - s) :=
  source_renewal (tournamentWeight n N κ) hk fun _ _ e u v =>
    tournamentWeight_join hkn N κ e u v

def criticalPartition (κ : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  tournamentPartition n (groupCriticalEpisodes (κ n) t n) (κ n) n

/-- The denominator is a sum over all labelled tournaments. No recurrence,
component estimate, or asymptotic equivalent is a premise. -/
theorem full_tournament_partition_limits (κ : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (t : ℝ) :
    Tendsto (fun n => hardTrimerZ (groupCriticalTrimerFugacity (κ n) t n) n /
        criticalPartition κ t n) atTop (nhds 1) ∧
    (∀ m : ℕ, Tendsto (fun n => ((n - 2 * m).choose m : ℝ) *
        groupCriticalTrimerFugacity (κ n) t n ^ m / criticalPartition κ t n)
      atTop (nhds (Real.exp (-(Real.exp (-t) / 3)) * (Real.exp (-t) / 3) ^ m /
        (m.factorial : ℝ)))) ∧
    Tendsto (fun n => 1 / criticalPartition κ t n)
      atTop (nhds (Real.exp (-(Real.exp (-t) / 3)))) :=
  critical_renewal_poisson_limits κ hκ hu t
    (fun n => tournamentPartition n (groupCriticalEpisodes (κ n) t n) (κ n))
    (fun _ => tournamentPartition_empty _ _ _)
    (fun _ _ hk hkn => tournamentPartition_recurrence hk hkn _ _)
    (fun _ hn => strongWeight_one hn _ _)
    (fun _ _ => strongWeight_two _ _ _)
    (fun _ hn => strongWeight_three hn _ _)

theorem criticalPartition_limit (κ : ℕ → ℝ)
    (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1) (t : ℝ) :
    Tendsto (criticalPartition κ t) atTop (nhds (Real.exp (Real.exp (-t) / 3))) := by
  have h := (full_tournament_partition_limits κ hκ hu t).2.2.inv₀ (Real.exp_pos _).ne'
  simpa only [one_div, inv_inv, Real.exp_neg (Real.exp (-t) / 3)] using h

end
end TongWorld.TemporalSelection
