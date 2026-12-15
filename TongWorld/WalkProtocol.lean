import TongWorld.LazyRecordTest
import TongWorld.WalkRejection

/-! # Cost and output law of the concrete repeatability protocol -/

namespace TongWorld.RecordTest
noncomputable section

variable {I X G : Type*} [Fintype I] [Nonempty I] [Fintype X]
    [Group G] [Fintype G] [MulAction G X]

/-- The second endpoint is already supplied on the slip, so the simulation
runs only the simultaneous pair walk. Both possible orders are included. -/
theorem sampledPair_rejection (σ : I → G) (hσ : Subgroup.closure (Set.range σ) = ⊤)
    (o : X) (reach : Function.Surjective (fun g : G => g • o)) (u v : X) :
    (∀ y, HasSum (fun k => fairFirstHit (sampledPair σ o) u v k y)
      (fair (sampledPair σ o) u v y : ℝ)) ∧
    twoRepeatSteps (sampledPair σ o) u v (recordSteps (Fintype.card I) (Fintype.card X)) ≤
      (256/127:ℝ) * Fintype.card X * recordSteps (Fintype.card I) (Fintype.card X) :=
  ⟨fairFirstHit_output (pairWalk_joint σ o _) (sampledPair_positive σ hσ o reach v u)
      (sampledPair_positive σ hσ o reach u v),
    two_repeat_steps (pairWalk_joint σ o _) (sampledPair_acceptance σ hσ o reach) u v _⟩

end
end TongWorld.RecordTest
