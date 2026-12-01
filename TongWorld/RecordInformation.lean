import TongWorld.EntropyStructure

/-! # Reversible copying and random records
The entropy calculation uses the actual joint laws before and after a Boolean
controlled-not operation, with entropy measured in nats. -/
namespace TongWorld
open scoped BigOperators

def reversibleCopy (p : Bool × Bool) : Bool × Bool := (p.1, xor p.1 p.2)

theorem reversibleCopy_involutive : Function.Involutive reversibleCopy := by
  intro p
  rcases p with ⟨x,m⟩
  cases x <;> cases m <;> rfl

noncomputable def blankJoint (x m : Bool) : ℝ := if m = false then 1/2 else 0
noncomputable def copiedJoint (x m : Bool) : ℝ := if m = x then 1/2 else 0

noncomputable def jointEntropy {A B : Type*} [Fintype A] [Fintype B]
    (p : A → B → ℝ) : ℝ := ∑ a, ∑ b, Real.negMulLog (p a b)

noncomputable def jointMutualInformation {A B : Type*} [Fintype A] [Fintype B]
    (p : A → B → ℝ) : ℝ :=
  (∑ a, Real.negMulLog (∑ b, p a b)) +
    (∑ b, Real.negMulLog (∑ a, p a b)) - jointEntropy p

theorem copy_pushforward (p : Bool × Bool) :
    copiedJoint p.1 p.2 = blankJoint (reversibleCopy p).1 (reversibleCopy p).2 := by
  rcases p with ⟨x,m⟩
  cases x <;> cases m <;> norm_num [copiedJoint, blankJoint, reversibleCopy]

theorem copying_information :
    jointMutualInformation blankJoint = 0 ∧
    jointMutualInformation copiedJoint = Real.log 2 ∧
    jointEntropy blankJoint = Real.log 2 ∧
    jointEntropy copiedJoint = jointEntropy blankJoint := by
  norm_num [jointMutualInformation, jointEntropy, blankJoint, copiedJoint,
    Real.negMulLog, Real.log_div]
  ring

/-- A uniformly random n-bit memory matches any prescribed history with exactly
2⁻ⁿ probability, obtained from the cardinality of the full bit-string space. -/
theorem uniform_record_match (n : ℕ) (history : Fin n → Bool) :
    (∑ memory : Fin n → Bool, if memory = history
      then (1 / (Fintype.card (Fin n → Bool) : ℝ)) else 0) =
      (2 : ℝ) ^ (-(n : ℤ)) := by
  classical
  simp [Fintype.card_fun, zpow_neg, zpow_natCast]

end TongWorld
