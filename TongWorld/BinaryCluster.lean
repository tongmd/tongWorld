import TongWorld.BinaryEvenLeading

/-! # Recovering the full interval of cluster points from interior values -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

/-- A convergent upper bound excludes points above b. Recurring agreement
with a function tending to each interior value gives those cluster points,
and closedness supplies both endpoints. -/
theorem binary_cluster_interval {f u : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 b))
    (hh : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ f ε ∧ f ε ≤ u ε)
    (hr : ∀ y : ℝ, 0 < y → y < b → ∃ v : ℝ → ℝ,
      Tendsto v (𝓝[>] 0) (𝓝 y) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ f ε = v ε) :
    {x | MapClusterPt x (𝓝[>] 0) f} = Set.Icc 0 b := by
  apply Set.Subset.antisymm
  · intro x hx
    have h := mapClusterPt_iff_frequently.mp hx
    constructor
    · by_contra! hneg
      obtain ⟨ε,ht,hε⟩ := ((h (Set.Iio 0) (Iio_mem_nhds hneg)).and_eventually hh).exists
      exact not_lt_of_ge hε.1 ht
    · by_contra! hgt
      obtain ⟨c,hbc,hcx⟩ := exists_between hgt
      have hl : ∀ᶠ ε in 𝓝[>] (0:ℝ), u ε < c := hu.eventually (gt_mem_nhds hbc)
      obtain ⟨ε,ht,hε,hc⟩ :=
        ((h (Set.Ioi c) (Ioi_mem_nhds hcx)).and_eventually (hh.and hl)).exists
      exact not_lt_of_ge (hε.2.trans hc.le) ht
  · rw [← closure_Ioo hb.ne]
    refine closure_minimal ?_ isClosed_setOf_clusterPt
    rintro y ⟨hy,hyb⟩
    obtain ⟨v,hv,heq⟩ := hr y hy hyb
    have hfreq : ∃ᶠ ε in 𝓝[>] (0:ℝ), f ε = v ε := by
      refine (nhdsGT_basis (0:ℝ)).frequently_iff.mpr fun δ hδ => ?_
      obtain ⟨ε,he,hlt,h⟩ := heq δ hδ
      exact ⟨ε,⟨he,hlt⟩,h⟩
    apply mapClusterPt_iff_frequently.mpr
    intro S hS
    have hmem : ∀ᶠ ε in 𝓝[>] (0:ℝ), v ε ∈ S := hv hS
    exact (hfreq.and_eventually hmem).mono fun ε h => h.1.symm ▸ h.2

end TongWorld.ArithmeticCuts
