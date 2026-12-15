import TongWorld.MarkedIntervals
import TongWorld.MarkedProcess

/-! # Joint probability generating functions of interval counts -/

namespace TongWorld.TemporalSelection
open Filter Set
open scoped Classical Topology
noncomputable section

/-- Counts in any finite family of disjoint half-open subintervals.
The limiting joint generating function factors into the generating
functions of Poisson laws with parameters intensity times length. -/
theorem trimer_interval_pgf {ι : Type*} [Fintype ι]
    (κ a b : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) (hu : ∀ n, κ n ≤ 1)
    (hb : ∀ n, b n ∈ Ico 0 (a n)) (t : ℝ)
    (l r z : ι → ℝ) (hl : ∀ j, 0 ≤ l j) (hr : ∀ j, r j ≤ 1)
    (hlr : ∀ j, l j ≤ r j)
    (hd : Pairwise (fun j k => Disjoint (Ioc (l j) (r j)) (Ioc (l k) (r k))))
    (hz : ∀ j, z j ∈ Icc (0:ℝ) 1) :
    Tendsto (noisyObservation κ a b t (fun _ w =>
      ∏ j, z j ^ trimerIntervalCount (l j) (r j) (componentSizes w))) atTop
      (𝓝 (∏ j, Real.exp ((Real.exp (-t) / 3 * (r j - l j)) * (z j - 1)))) := by
  let f (D i : ℕ) := intervalMark l r z (((i:ℝ) + 1) / D)
  have hf (D i : ℕ) (_ : i < D) : f D i ∈ Icc (0:ℝ) 1 :=
    intervalMark_mem l r z hz _
  have hp := noisy_position_limit κ a b hκ hu hb t hf (intervalGrid_limit l r z hl hr hlr hd hz)
  have he : positionTest f = fun _ w =>
      ∏ j, z j ^ trimerIntervalCount (l j) (r j) (componentSizes w) := by
    funext _ w
    exact markedProduct_intervals l r z (componentSizes w)
  rw [he, add_sub_cancel_left, Finset.mul_sum, Real.exp_sum] at hp
  convert hp using 3
  congr 1
  ring

end
end TongWorld.TemporalSelection
