import TongWorld.TriDetect

/-! # Necessary rank budget for a split with two reversed axes -/

namespace TongWorld.ArithmeticCuts.TriCut

open Matrix Module
variable {n a b R l : ℕ} {K : Type*} [Field K]

private theorem fixed_ker {A B : Matrix (Fin n) (Fin n) K} (h : A+B=1)
    (x : Fin n → K) (hx : B *ᵥ x = 0) : A *ᵥ x = x := by
  simpa only [add_mulVec,hx,add_zero,one_mulVec] using
    (congrArg (fun M : Matrix (Fin n) (Fin n) K => M *ᵥ x) h)

private theorem split_sum_rank {A B : Matrix (Fin n) (Fin n) K} (h : A+B=1) :
    n ≤ A.rank+B.rank := by
  have hi : LinearMap.ker B.mulVecLin ≤ LinearMap.range A.mulVecLin :=
    fun x hx => ⟨x,fixed_ker h x hx⟩
  have hs := Submodule.finrank_mono hi
  have hb := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at hb
  unfold Matrix.rank
  omega

/-- For A supported in an upper-right a-by-b rectangle, ker B injects
into the interval [n-b,a) when A+B=1. -/
theorem corner_rank {A B : Matrix (Fin n) (Fin n) K} (h : A+B=1)
    (ha : a ≤ n) (hb : b ≤ n)
    (hr : ∀ i j : Fin n, a ≤ i.val → A i j = 0)
    (hc : ∀ i j : Fin n, j.val < n-b → A i j = 0) :
    n ≤ B.rank + (a+b-n) := by
  let L : LinearMap.ker B.mulVecLin →ₗ[K] (Fin (a+b-n) → K) := {
    toFun := fun x i => x.val ⟨n-b+i.val,by omega⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he : A *ᵥ x.val = x.val := fixed_ker h _ x.property
    have hz (i : Fin n) (hi : n-b ≤ i.val) : x.val i = 0 := by
      by_cases hi' : a ≤ i.val
      · rw [← he]
        change ∑ j, A i j * x.val j = 0
        exact Finset.sum_eq_zero fun j _ => by rw [hr i j hi',zero_mul]
      let j : Fin (a+b-n) := ⟨i.val-(n-b),by omega⟩
      have hji : (⟨n-b+j.val,by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
      change x.val i = 0
      have hz' : x.val ⟨n-b+j.val,by omega⟩ = 0 := congrFun hx j
      rwa [hji] at hz'
    apply Subtype.ext
    change x.val = 0
    rw [← he]
    funext i
    change ∑ j, A i j * x.val j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : n-b ≤ j.val
    · rw [hz j hj,mul_zero]
    rw [hc i j (by omega),zero_mul]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,Fintype.card_fin] at hdim
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at hB
  unfold Matrix.rank
  omega

variable [NeZero n] {A B : Table n K}

/-- The slice at input 0 with reversed columns, so the top coefficient gives 1. -/
def startSlice (T : Table n K) : Matrix (Fin n) (Fin n) K :=
  .of fun i j => T 0 i j.rev

private theorem start_sum (h : Splits A B) : startSlice A + startSlice B = 1 := by
  ext i j
  change A 0 i j.rev + B 0 i j.rev = _
  rw [h,Matrix.one_apply,Fin.val_rev,Fin.val_zero]
  exact if_congr (by omega) rfl rfl

/-- The slice restrictions on the longer summand are the only ones needed. -/
def Starts (l : ℕ) (T : Table n K) : Prop :=
  (startSlice T).rank ≤ l ∧ (startSlice (turn T)).rank ≤ l ∧
    (startSlice (turn (turn T))).rank ≤ l

/-- A reversed axis is unused from index a onwards. At zero the slice
uses at most R+1-a ranks. -/
def ReversedAxis (R a : ℕ) (T : Table n K) : Prop :=
  (∀ i j k : Fin n, a ≤ i.val → T i j k = 0) ∧
    (startSlice T).rank + a ≤ R+1

/-- Two reversed axes already force the coefficient-length threshold,
even with arbitrary third axis and arbitrary residual subject to three slice bounds. -/
theorem axis_budget (h : Splits A B) (hl : l < n) (hB : Starts l B)
    (hx : ReversedAxis R a A) (hy : ReversedAxis R b (turn A)) :
    4*n ≤ 2*R+3*l+2 := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  obtain ⟨h₁,h₂,h₃⟩ := hB
  have sx := split_sum_rank (start_sum h)
  have sy := split_sum_rank (start_sum h.turn)
  by_cases hhi : n ≤ R
  · -- The two cut lengths can always be replaced by their truncations at n.
    have hs := corner_rank (a:=min a n) (b:=min b n) (start_sum h.turn.turn)
      (min_le_right _ _) (min_le_right _ _)
      (fun i j hi => hx i j.rev 0 (by omega))
      (fun i j hj => hy j.rev 0 i (by rw [Fin.val_rev]; omega))
    omega
  have hs := corner_rank (a:=a) (b:=b) (start_sum h.turn.turn)
    (by omega) (by omega) (fun i j hi => hx i j.rev 0 hi)
    (fun i j hj => hy j.rev 0 i (by rw [Fin.val_rev]; omega))
  omega

end TongWorld.ArithmeticCuts.TriCut
