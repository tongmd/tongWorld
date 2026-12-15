import TongWorld.MarkedTransfer
import TongWorld.MarkedEnumeration
import TongWorld.DistinctGrid
import TongWorld.NoisyTournamentWindow

/-!
# Poisson limit for trimer locations on the actual condensation order

Use the one-based rank i/D, with D the number of components of the given
tournament. Both the total number of components and the trimer ranks are
read from the graph. The argument covers bounded grid tests with limiting
means, including continuous Laplace tests and discontinuous interval marks.
-/

namespace TongWorld.TemporalSelection
open Filter Set
open scoped Classical Topology
noncomputable section

/-- The mark at position i+1 is taken from row D of the grid. -/
def positionTest (f : ℕ → ℕ → ℝ) (n : ℕ) (w : TournamentWorld n) : ℝ :=
  markedProduct (f (componentSizes w).length) (componentSizes w)

theorem markedProduct_mem (sizes : List ℕ) (g : ℕ → ℝ)
    (hg : ∀ i, i < sizes.length → g i ∈ Icc (0:ℝ) 1) :
    markedProduct g sizes ∈ Icc (0:ℝ) 1 := by
  induction sizes generalizing g with
  | nil => simp
  | cons s l ih =>
    rw [markedProduct_cons]
    have h := ih (fun i => g (i+1)) (fun i hi => hg _ (by simpa using hi))
    by_cases hs : s = 3
    · have h0 := hg 0 (by simp)
      rw [if_pos hs]
      exact ⟨mul_nonneg h0.1 h.1, (mul_le_of_le_one_left h.1 h0.2).trans h.2⟩
    · simpa only [if_neg hs, one_mul] using h

theorem positionTest_mem {f : ℕ → ℕ → ℝ}
    (hf : ∀ D i, i < D → f D i ∈ Icc (0:ℝ) 1) (n : ℕ) (w : TournamentWorld n) :
    positionTest f n w ∈ Icc (0:ℝ) 1 :=
  markedProduct_mem _ _ (hf _)

/-- For fixed count m, the limiting marked coefficient is the unmarked
coefficient times the m-th power of the grid mean. -/
theorem marked_class_limit (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (t : ℝ) (m : ℕ) {f : ℕ → ℕ → ℝ} {a : ℝ}
    (hf : ∀ D i, i < D → f D i ∈ Icc (0:ℝ) 1)
    (ha : Tendsto (fun D => (∑ i ∈ Finset.range D, f D i) / (D : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n =>
      ∑ w ∈ Finset.univ.filter (modularClass m n),
        (tournamentWeight n (groupCriticalEpisodes (κ n) t n) (κ n) n w / n.factorial) *
          positionTest f n w)
      atTop (𝓝 ((Real.exp (-t)/3)^m / (m.factorial:ℝ) * a^m)) := by
  have ht : Tendsto (fun n : ℕ => n - 2*m) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k + 2*m)] with n hn
    omega
  refine ((modularClass_limit κ hκ hu t m).mul
    ((distinctGrid_limit m f hf ha).comp ht)).congr' ?_
  filter_upwards [eventually_ge_atTop (3*m)] with n hn
  simp only [Function.comp_apply, modularClass_partition]
  have hpos : (0:ℝ) < (n-2*m).choose m :=
    by exact_mod_cast (Nat.choose_pos (by omega : m ≤ n-2*m))
  rw [show (∑ w ∈ Finset.univ.filter (modularClass m n),
        (tournamentWeight n (groupCriticalEpisodes (κ n) t n) (κ n) n w / n.factorial) *
          positionTest f n w) =
      (∑ w ∈ Finset.univ.filter (modularClass m n),
        tournamentWeight n (groupCriticalEpisodes (κ n) t n) (κ n) n w *
          markedProduct (f (n-2*m)) (componentSizes w)) / n.factorial by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro w hw
        rw [positionTest, (componentSizes_modular (Finset.mem_filter.mp hw).2).1, div_mul_eq_mul_div],
      marked_modularClass_partition]
  field_simp
  ring

theorem marked_partition_limit (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (t : ℝ) {f : ℕ → ℕ → ℝ} {a : ℝ}
    (hf : ∀ D i, i < D → f D i ∈ Icc (0:ℝ) 1)
    (ha : Tendsto (fun D => (∑ i ∈ Finset.range D, f D i) / (D : ℝ)) atTop (𝓝 a)) :
    Tendsto (weightedObservation κ t (positionTest f)) atTop
      (𝓝 (Real.exp ((Real.exp (-t)/3) * a))) := by
  let W (n : ℕ) (w : TournamentWorld n) :=
    tournamentWeight n (groupCriticalEpisodes (κ n) t n) (κ n) n w / n.factorial
  have hw (n w) : 0 ≤ W n w :=
    div_nonneg (pow_nonneg (tournament_score_mem_Ioc ⟨(hκ n).le, hu n⟩ w).1.le _) (by positivity)
  let μ := Real.exp (-t)/3
  have hm : HasSum (fun m : ℕ => μ^m / (m.factorial : ℝ)) (Real.exp μ) := by
    simpa only [one_pow,mul_one] using marked_exp_series μ 1
  have ht : Tendsto (fun n => ∑ w, W n w) atTop (𝓝 (Real.exp μ)) := by
    simpa only [W, μ, ← Finset.sum_div,criticalPartition,tournamentPartition] using
      criticalPartition_limit κ hκ hu t
  have hc (m : ℕ) : Tendsto (fun n => ∑ w ∈ Finset.univ.filter (modularClass m n), W n w)
      atTop (𝓝 (μ^m / (m.factorial:ℝ))) := by
    simpa only [W,μ, ← Finset.sum_div,eventPartition] using modularClass_limit κ hκ hu t m
  refine (marked_class_transfer W (positionTest f) hw (positionTest_mem hf) hm
      (marked_exp_series μ a) ht hc (fun m => marked_class_limit κ hκ hu t m hf ha)).congr ?_
  intro n
  rw [weightedObservation, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by dsimp only [W]; ring

/-- The probability generating functional in the positive-record model.
Perfect records are obtained by setting a=1 and b=0. -/
theorem noisy_position_limit (κ a b : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) (hb : ∀ n, b n ∈ Ico 0 (a n)) (t : ℝ)
    {f : ℕ → ℕ → ℝ} {u : ℝ}
    (hf : ∀ D i, i < D → f D i ∈ Icc (0:ℝ) 1)
    (ha : Tendsto (fun D => (∑ i ∈ Finset.range D, f D i) / (D : ℝ)) atTop (𝓝 u)) :
    Tendsto (noisyObservation κ a b t (positionTest f)) atTop
      (𝓝 (Real.exp ((Real.exp (-t)/3) * (u - 1)))) := by
  have h := noisy_tournament_observation_limit κ a b hκ hu hb (positionTest f)
    (positionTest_mem hf) (Y := fun s => Real.exp (Real.exp (-s)/3*u))
    (by fun_prop) (fun s => marked_partition_limit κ hκ hu s hf ha) t
  rw [mul_sub, mul_one, Real.exp_sub]
  exact h

/-- Laplace functional of the trimer point process. It is computed over
all tournaments and tends to that of the homogeneous Poisson process. -/
theorem trimer_laplace_limit (κ a b : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hu : ∀ n, κ n ≤ 1) (hb : ∀ n, b n ∈ Ico 0 (a n)) (t : ℝ)
    (g : ℝ → ℝ) (hg : Continuous g) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) :
    Tendsto (noisyObservation κ a b t (positionTest
      (fun D i => Real.exp (-g (((i:ℝ)+1) / D))))) atTop
      (𝓝 (Real.exp ((Real.exp (-t)/3) * ((∫ x in (0:ℝ)..1, Real.exp (-g x)) - 1)))) := by
  refine noisy_position_limit κ a b hκ hu hb t ?_
    (rightGrid_limit (fun x => Real.exp (-g x)) (by fun_prop))
  intro D i hi
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hx : ((i:ℝ)+1) / D ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hd).mpr (by exact_mod_cast hi)⟩
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h0 _ hx))⟩

end
end TongWorld.TemporalSelection
