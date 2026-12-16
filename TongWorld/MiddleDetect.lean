import TongWorld.MiddleMatrix
import TongWorld.MiddleChoice
import TongWorld.ParamBridge

/-! # The lower rank test with a parameter in one slice -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut

variable {n R d : ℕ} [NeZero n] {K : Type*} [Field K]

private theorem extend_test (B : Table n K) (f g : V n K) (i j : Slot n) :
    RatFunc.C (testBlock B f g i j) =
    block (slice (paramTable B) (paramVec f)) (slice (paramTable B) (paramVec g))
      (slice (paramTable B) (Pi.single 0 1)) i j := by
  have h₀ : paramVec (K:=K) (n:=n) (Pi.single 0 1) = Pi.single 0 1 := by
    funext l
    simp [paramVec,Pi.single_apply,apply_ite RatFunc.C]
  rw [← h₀]
  have hs : i.1+j.1 = 0 ∨ i.1+j.1 = 1 ∨ i.1+j.1 = 2 := by omega
  rcases hs with hs|hs|hs <;>
    simp [testBlock,block,hs,apply_ite RatFunc.C,slice,map_sum,map_mul,paramTable,paramVec]

theorem choice_param {A B : Table n K} (hs : Splits A B) (hc : Choice R d A) :
    Param (n-d) B := by
  obtain ⟨t,f,g,h,_,hf,hg,hh,ht,_,_,hy,hz⟩ := hc
  refine ⟨f,g,h,?_⟩
  have he : block (slice (paramTable B) (paramVec f))
      (slice (paramTable B) (fun i => (1-RatFunc.X)*paramVec g i + RatFunc.X*paramVec h i))
      (slice (paramTable B) (Pi.single 0 1)) =
      affine (testBlock B f g) (testBlock B f h) := by
    ext i j
    rw [affine_apply,extend_test,extend_test,block_affine]
  rw [he]
  exact le_trans (by omega) (two_targets hs hf hg hh ht (Nat.sub_le _ _) hy hz)

/-- Only the last t-d positions of each target have to be reached.
This allows the period bound to relax by d. -/
theorem param_test_extended (K : Type*) [Field K] [Fintype K] (hR : R < n) (hn : 2*R ≤ n+d)
    (hd : 3*R ≤ n+2*d+5) : ParamTest n R (n-d) K := by
  intro A B hs h₁ h₂ h₃
  rcases choose_three_extended hR hn hd h₁ h₂ h₃ with h|h|h
  · exact .inl (choice_param hs h)
  · exact .inr (.inl (choice_param hs.turn h))
  · exact .inr (.inr (choice_param hs.turn.turn h))

theorem param_test (K : Type*) [Field K] [Fintype K] (hr : 2 ≤ R) (hn : 2*R ≤ n)
    (hd : 3*R ≤ n+2*d+5) : ParamTest n R (n-d) K :=
  param_test_extended K (by omega) (by omega) hd

end TongWorld.ArithmeticCuts.Pencil
