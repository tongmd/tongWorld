import TongWorld.PivotSwitch
import TongWorld.SwitchSmall

/-! # Passing from cyclic pivot choices to the two-parameter rank test -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix Module TriCut
open private lift_order lift_null lift_splits lift_reaches short_reaches from TongWorld.DuoDetect
open private high_pivots from TongWorld.PivotSwitch

/-- With seven or more omissions the successful source can be in any mode. -/
def Rotating (n R d : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ {t : ℕ} {X Y Z : Submodule K (V n K)}, t ≤ R → d+2 ≤ t → 7 ≤ R-t →
    n-R ≤ finrank K X → n-R ≤ finrank K Y → n-R ≤ finrank K Z →
    X ≤ tail n K t → Y ≤ tail n K t → Z ≤ tail n K t →
    (∃ i : Fin n, i.val = t ∧ Pivot X i) →
    Switch (Pivot X) (Pivot Y) (Pivot Z) d ∨
    Switch (Pivot Y) (Pivot Z) (Pivot X) d ∨
    Switch (Pivot Z) (Pivot X) (Pivot Y) d

variable {n R d t : ℕ} [NeZero n] {K : Type*} [Field K]

/-- When the suffix has at most one position, constant first-stage lines suffice. -/
private theorem short_param {A B : Table n K} {f : V n K}
    (hs : Splits A B) (hf : f ∈ null A) (ho : AtOrder f t)
    (hn : 2*R ≤ n+d) (ht : t ≤ R) (hu : t-d ≤ 1)
    (hx : n-R ≤ finrank K (null A)) (hy : n-R ≤ finrank K (null (turn A)))
    (hz : n-R ≤ finrank K (null (turn (turn A))))
    (hx' : null A ≤ tail n K t) (hy' : null (turn A) ≤ tail n K t)
    (hz' : null (turn (turn A)) ≤ tail n K t) :
    DuoParam (n-d) B := by
  obtain ⟨g,hg,hgy⟩ := short_reaches hn ht ho hx hy hx' hy' hu
  obtain ⟨h,hh,hhz⟩ := short_reaches hn ht ho hx hz hx' hz' hu
  refine ⟨f,g,0,h,0,?_⟩
  have line (v : V n K) : lineVec v 0 = paramVec v := by
    funext i
    simp [lineVec,paramVec]
  rw [line,line]
  have he : block (slice (paramTable (paramTable B)) (paramVec (paramVec f)))
      (slice (paramTable (paramTable B)) (fun i =>
        (1-RatFunc.X)*paramVec (paramVec g) i + RatFunc.X*paramVec (paramVec h) i))
      (slice (paramTable (paramTable B)) (Pi.single 0 1)) =
      affine (testBlock (paramTable B) (paramVec f) (paramVec g))
        (testBlock (paramTable B) (paramVec f) (paramVec h)) := by
    ext i j
    rw [affine_apply,extend_test,extend_test,block_affine]
  rw [he]
  exact le_trans (by omega) (two_targets (lift_splits hs) (lift_null hf)
    (lift_null hg) (lift_null hh) (lift_order ho) (Nat.sub_le _ _)
    (lift_reaches (fun _ h => lift_null h) hgy) (lift_reaches (fun _ h => lift_null h) hhz))

private theorem rotating_preferred {A B : Table n K}
    (hk : R+12 ≤ n) (hr : R ≤ d+11) (hc : Rotating n R d K)
    (hs : Splits A B) (h₁ : (flat A).rank ≤ R) (h₂ : (flat (turn A)).rank ≤ R)
    (h₃ : (flat (turn (turn A))).rank ≤ R) (ha : Preferred A) :
    DuoParam (n-d) B ∨ DuoParam (n-d) (turn B) ∨ DuoParam (n-d) (turn (turn B)) := by
  obtain ⟨t,f,hf,ho,hx',hy',hz',hxy,hxz⟩ := ha
  have hdim (T : Table n K) (h : (flat T).rank ≤ R) : n-R ≤ finrank K (null T) := by
    have := null_size T
    omega
  have hx := hdim _ h₁
  have hy := hdim _ h₂
  have hz := hdim _ h₃
  obtain ⟨i,hi,_⟩ := ho.2
  have hp : Pivot (null A) i := pivot_order.mpr ⟨f,hf,hi.symm ▸ ho⟩
  have ht : t ≤ R := by
    have hm := Submodule.finrank_mono hx'
    rw [tail_rank _ (by omega : t ≤ n)] at hm
    omega
  by_cases hu : t-d ≤ 1
  · exact .inl (short_param hs hf ho (by omega) ht hu hx hy hz hx' hy' hz')
  by_cases hq : R-t ≤ 6
  · have target (S : Submodule K (V n K)) (hdim : n-R ≤ finrank K S)
        (htail : S ≤ tail n K t) (htie : PreferMissing (null A) S t) :
        HighOptions (Pivot (null A)) (Pivot S) i.val (i.val-d) := by
      rw [hi,HighOptions,← high_pivots,inf_eq_left.mpr htail]
      exact small_eleven ht (by omega) hq hk hr hx hdim hx' htail htie
    exact .inl (switch_param hs ⟨i,hp,target _ hy hy' hxy,target _ hz hz' hxz⟩)
  rcases hc ht (by omega) (by omega) hx hy hz hx' hy' hz' ⟨i,hi,hp⟩ with h|h|h
  · exact .inl (switch_param hs h)
  · exact .inr (.inl (switch_param hs.turn h))
  · exact .inr (.inr (switch_param hs.turn.turn h))

/-- A cyclic switch at every remaining triple completes the test. -/
theorem rotating_test (hk : R+12 ≤ n) (hr : R ≤ d+11)
    (hc : Rotating n R d K) : DuoTest n R (n-d) K := by
  intro A B hs h₁ h₂ h₃
  rcases preferred_of_three (by omega : R < n) h₁ with h|h|h
  · exact rotating_preferred hk hr hc hs h₁ h₂ h₃ h
  · rcases rotating_preferred hk hr hc hs.turn h₂ h₃ h₁ h with h|h|h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl h
  rcases rotating_preferred hk hr hc hs.turn.turn h₃ h₁ h₂ h with h|h|h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

end TongWorld.ArithmeticCuts.Pencil
