import TongWorld.GridReconstruction

/-! # A uniform threshold for every pair of laws on fixed finite sets -/

namespace TongWorld.ArithmeticCuts
open Filter Topology

variable (I K : Type*) [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Take the intersection over all binary operations, without having to
enumerate group structures or their proof fields. -/
theorem uniform_reconstruction (hn : 2 ≤ Fintype.card I)
    (h : Fintype.card I = Fintype.card K) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (_ : AddCommGroup I) (_ : AddCommGroup K),
      sameGridTests (fun i j : I => i+j) (fun i j : K => i+j) (Fintype.card I) ε ↔
        Nonempty (I ≃+ K) := by
  let P (D : I → I → I) (E : K → K → K) := sameGridTests D E (Fintype.card I)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ D E,
      ((∀ᶠ δ : ℝ in 𝓝[>] 0, P D E δ) → P D E ε) ∧
      ((∀ᶠ δ : ℝ in 𝓝[>] 0, ¬ P D E δ) → ¬ P D E ε) := by
    refine eventually_all.mpr fun D => eventually_all.mpr fun E => ?_
    apply Eventually.and
    · by_cases he : ∀ᶠ δ : ℝ in 𝓝[>] 0, P D E δ
      · exact he.mono fun _ hd _ => hd
      · exact Eventually.of_forall fun _ h' => (he h').elim
    · by_cases he : ∀ᶠ δ : ℝ in 𝓝[>] 0, ¬ P D E δ
      · exact he.mono fun _ hd _ => hd
      · exact Eventually.of_forall fun _ h' => (he h').elim
  filter_upwards [hall] with ε he
  intro gi gk
  have hr := grid_reconstruction I K hn h
  have ht := he (fun i j : I => i+j) (fun i j : K => i+j)
  constructor
  · intro ha
    by_contra hne
    exact ht.2 (hr.mono fun _ hs => mt hs.mp hne) ha
  · intro hi
    exact ht.1 (hr.mono fun _ hs => hs.mpr hi)

theorem reciprocal_reconstruction (hn : 2 ≤ Fintype.card I)
    (h : Fintype.card I = Fintype.card K) :
    ∀ᶠ t : ℕ in atTop, ∀ (_ : AddCommGroup I) (_ : AddCommGroup K),
      sameGridTests (fun i j : I => i+j) (fun i j : K => i+j) (Fintype.card I) (1/(t:ℝ)) ↔
        Nonempty (I ≃+ K) := by
  have ht : Tendsto (fun t : ℕ => 1/(t:ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop 0] with t hpos
    exact show (0:ℝ) < 1/t by positivity
  exact ht.eventually (uniform_reconstruction I K hn h)

end TongWorld.ArithmeticCuts
