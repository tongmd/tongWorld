import TongWorld.PairOrbitWalk
import TongWorld.LazyOrbitMixing

/-!
# The record experiment with a concrete walk length

The same buttons act simultaneously on the two states. The group
and its list of generators may depend on the sampled world.
-/

namespace TongWorld.RecordTest
open TongWorld.TemporalSelection
open scoped Classical
noncomputable section

/-- Length used for each fresh independent word. -/
def recordSteps (d n : ℕ) : ℕ :=
  ⌈2 * (d:ℝ) * (n:ℝ)^4 * Real.log ((n:ℝ) / (1 / (128 * n)))⌉₊

variable {X I G : Type*} [Fintype X] [Fintype I] [Nonempty I]
    [Group G] [Fintype G] [MulAction G X]

def sampledPair (σ : I → G) (o : X) : PairLaw X :=
  pairWalk σ o (recordSteps (Fintype.card I) (Fintype.card X))

/-- Joint sampling accuracy for every second endpoint, without a
mixing hypothesis on the action or on its group of permutations. -/
theorem sampledPair_tv (σ : I → G) (hσ : Subgroup.closure (Set.range σ) = ⊤) (o v : X) :
    jointTV (ideal G o) (sampledPair σ o) v ≤ 1 / (128 * Fintype.card X : ℚ) := by
  rw [sampledPair, pairWalk_tv]
  exact LazyOrbit.mixing_tolerance _ (pair_connected σ hσ o v) (originPair G o v)
    (pair_card_le G o v) (Nat.le_ceil _)

theorem sampledPair_acceptance (σ : I → G) (hσ : Subgroup.closure (Set.range σ) = ⊤)
    (o : X) (reach : Function.Surjective (fun g : G => g • o)) (v u : X) :
    1 / (Fintype.card X : ℚ) - 1 / (128 * Fintype.card X) ≤ mass (sampledPair σ o) v u :=
  acceptance_lower o reach (pairWalk_joint σ o _) (sampledPair_tv σ hσ o) v u

theorem sampledPair_positive (σ : I → G) (hσ : Subgroup.closure (Set.range σ) = ⊤)
    (o : X) (reach : Function.Surjective (fun g : G => g • o)) (v u : X) :
    0 < mass (sampledPair σ o) v u := by
  letI : Nonempty X := ⟨o⟩
  refine lt_of_lt_of_le ?_ (sampledPair_acceptance σ hσ o reach v u)
  have hx : 0 < (Fintype.card X : ℚ) := by positivity
  exact sub_pos.mpr (one_div_lt_one_div_of_lt hx (by linarith))

variable [FaithfulSMul G X]

theorem sampledPair_noncommuting (σ : I → G) (hσ : Subgroup.closure (Set.range σ) = ⊤)
    (o : X) (reach : Function.Surjective (fun g : G => g • o))
    {g h : G} (hne : g*h ≠ h*g) :
    agreement (sampledPair σ o) ≤ 27/32 :=
  one_round_bound o reach hne (pairWalk_joint σ o _) (sampledPair_tv σ hσ o)

theorem sampledPair_commuting (σ : I → G) (hσ : Subgroup.closure (Set.range σ) = ⊤)
    (o : X) (reach : Function.Surjective (fun g : G => g • o))
    (hc : ∀ g h : G, g*h = h*g) :
    agreement (sampledPair σ o) = 1 :=
  commuting_agreement o reach hc (pairWalk_joint σ o _)
    (sampledPair_positive σ hσ o reach) (pairWalk_supported σ o _)

/-- Uniform lazy button words give the geometric bound for an arbitrary
finite prior of positive commuting mass. -/
theorem sampledPair_posterior {W : Type*} [Fintype W]
    (H : W → Type*) [∀ w, Group (H w)] [∀ w, Fintype (H w)]
    [∀ w, MulAction (H w) X] [∀ w, FaithfulSMul (H w) X]
    (σ : ∀ w, I → H w) (hσ : ∀ w, Subgroup.closure (Set.range (σ w)) = ⊤)
    (o : X) (reach : ∀ w, Function.Surjective (fun g : H w => g • o))
    (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1)
    (ha : 0 < priorMass μ (commutingWorld H)) (M : ℕ) :
    0 ≤ 1 - worldPosterior μ (passRate (fun w => sampledPair (σ w) o)) (commutingWorld H) M ∧
    1 - worldPosterior μ (passRate (fun w => sampledPair (σ w) o)) (commutingWorld H) M ≤
      ((1 - priorMass μ (commutingWorld H)) / priorMass μ (commutingWorld H)) * (27/32)^M :=
  posterior_bound H o reach _ (fun w => pairWalk_joint (σ w) o _)
    (fun w => pairWalk_supported (σ w) o _) (fun w => sampledPair_tv (σ w) (hσ w) o)
    μ hμ hm ha M

end
end TongWorld.RecordTest
