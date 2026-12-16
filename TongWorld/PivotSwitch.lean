import TongWorld.DuoDetect

/-! # Choosing a source pivot independently of the least target orders -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut
open private lift_order lift_null line_null lift_splits lift_reaches safe_reaches from TongWorld.DuoDetect

variable {n d t u : ℕ} {K : Type*} [Field K]

/-- Only target pivots at or above the order of the source are used. -/
def HighOptions (X Y : Fin n → Prop) (t u : ℕ) : Prop :=
  Options X (fun i => t ≤ i.val ∧ Y i) t u

/-- The source pivot is common to both targets. The shifts can differ. -/
def Switch (X Y Z : Fin n → Prop) (d : ℕ) : Prop :=
  ∃ i : Fin n, X i ∧ HighOptions X Y i.val (i.val-d) ∧ HighOptions X Z i.val (i.val-d)

private theorem high_pivots (S : Submodule K (V n K)) (t : ℕ) :
    Pivot (S ⊓ tail n K t : Submodule K (V n K)) =
      fun i => t ≤ i.val ∧ Pivot S i := by
  funext i
  apply propext
  constructor
  · rintro ⟨x,hx,hi⟩
    exact ⟨le_of_not_gt fun h => hi.1 (hx.2 i h),x,hx.1,hi⟩
  · rintro ⟨ht,x,hx,hi⟩
    exact ⟨x,⟨hx, fun j hj => hi.2 j (Fin.lt_def.mpr (hj.trans_le ht))⟩,hi⟩

private theorem high_target
    {X S : Submodule K (V n K)} {S' : Submodule (RatFunc K) (V n (RatFunc K))} {f : V n K}
    (hf : AtOrder f t) (h : HighOptions (Pivot X) (Pivot S) t u)
    (hlift : ∀ v ∈ S, paramVec v ∈ S') :
    ∃ g ∈ X, ∃ g' ∈ X, Reaches S' (paramVec f) (lineVec g g') u := by
  let T := S ⊓ tail n K t
  have ht : T ≤ tail n K t := inf_le_right
  have hl : ∀ v ∈ T, paramVec v ∈ S' := fun v hv => hlift v hv.1
  have hopt : Options (Pivot X) (Pivot T) t u := by
    unfold T
    rw [high_pivots]
    exact h
  rcases hopt with ⟨i,hi,hti,hp⟩|⟨i,j,hi,hj,hti,hij,hp⟩
  · obtain ⟨g,hg,hgi⟩ := pivot_order.mp hi
    refine ⟨g,hg,0,X.zero_mem,?_⟩
    rw [show lineVec g 0 = paramVec g by funext i; simp [lineVec,paramVec]]
    exact lift_reaches hl (safe_reaches hf hgi ht hti hp)
  · obtain ⟨g,hg,hgi⟩ := pivot_order.mp hi
    obtain ⟨g',hg',hgj⟩ := pivot_order.mp hj
    refine ⟨g,hg,g',hg',pair_reaches (a:=i.val-t) (b:=j.val-t) ht hf ?_ ?_ (by omega) hl hp⟩
    · rwa [Nat.add_sub_of_le hti.le]
    · rwa [Nat.add_sub_of_le (hti.trans hij).le]

variable [NeZero n]

/-- Two successful target tests at any source pivot yield the required minor. -/
theorem switch_param {A B : Table n K} (hs : Splits A B)
    (ha : Switch (Pivot (null A)) (Pivot (null (turn A))) (Pivot (null (turn (turn A)))) d) :
    DuoParam (n-d) B := by
  obtain ⟨i,hi,h₁,h₂⟩ := ha
  obtain ⟨f,hf,ho⟩ := pivot_order.mp hi
  obtain ⟨g,hg,g',hg',hy⟩ := high_target ho h₁ (fun _ h => lift_null h)
  obtain ⟨h,hh,h',hh',hz⟩ := high_target ho h₂ (fun _ h => lift_null h)
  refine ⟨f,g,g',h,h',?_⟩
  have he : block (slice (paramTable (paramTable B)) (paramVec (paramVec f)))
      (slice (paramTable (paramTable B)) (fun i =>
        (1-RatFunc.X)*paramVec (lineVec g g') i + RatFunc.X*paramVec (lineVec h h') i))
      (slice (paramTable (paramTable B)) (Pi.single 0 1)) =
      affine (testBlock (paramTable B) (paramVec f) (lineVec g g'))
        (testBlock (paramTable B) (paramVec f) (lineVec h h')) := by
    ext i j
    rw [affine_apply,extend_test,extend_test,block_affine]
  rw [he]
  exact le_trans (by omega) (two_targets (lift_splits hs) (lift_null hf)
    (line_null hg hg') (line_null hh hh') (lift_order ho) (Nat.sub_le _ _) hy hz)

end TongWorld.ArithmeticCuts.Pencil
