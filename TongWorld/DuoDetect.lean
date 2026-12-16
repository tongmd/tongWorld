import TongWorld.DuoOption
import TongWorld.DuoReach
import TongWorld.MiddleDetect

/-! # Detecting two independent affine families of contractions -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix Module TriCut

variable {n R d t u : ℕ} {K : Type*} [Field K]

private theorem lift_order {f : V n K} (hf : AtOrder f t) :
    AtOrder (paramVec f) t := by
  obtain ⟨h,i,rfl,hne⟩ := hf
  refine ⟨fun j hj => ?_,i,rfl,?_⟩
  · simp [paramVec,h j hj]
  · exact (map_ne_zero RatFunc.C).mpr hne

private theorem lift_null {A : Table n K} {f : V n K} (hf : f ∈ null A) :
    paramVec f ∈ null (paramTable A) := by
  change f ᵥ* flat A = 0 at hf
  change paramVec f ᵥ* flat (paramTable A) = 0
  funext jk
  have h : ∑ i, f i * A i jk.1 jk.2 = 0 := congrFun hf jk
  change ∑ i, RatFunc.C (f i) * RatFunc.C (A i jk.1 jk.2) = 0
  rw [← map_zero RatFunc.C,← h,map_sum]
  simp only [map_mul]

private theorem line_null {A : Table n K} {g h : V n K} (hg : g ∈ null A) (hh : h ∈ null A) :
    lineVec g h ∈ null (paramTable A) :=
  (null (paramTable A)).add_mem (lift_null hg)
    ((null (paramTable A)).smul_mem RatFunc.X (lift_null hh))

private theorem lift_splits {A B : Table n K} (h : Splits A B) :
    Splits (paramTable A) (paramTable B) := by
  intro i j k
  simp only [paramTable,← map_add,h i j k,apply_ite RatFunc.C,map_one,map_zero]

/-- It suffices to lift witnesses for the coordinate vectors in the suffix. -/
private theorem lift_reaches {S : Submodule K (V n K)}
    {S' : Submodule (RatFunc K) (V n (RatFunc K))} {f g : V n K}
    (hlift : ∀ v ∈ S, paramVec v ∈ S') (h : Reaches S f g u) :
    Reaches S' (paramVec f) (paramVec g) u := by
  apply reach_pivots
  intro i hi
  let z : V n K := Pi.single i 1
  have hz : z ∈ tail n K (n-u) := fun j hj => Pi.single_eq_of_ne (by omega) _
  obtain ⟨v,hv,hzv⟩ := h z hz
  refine ⟨paramVec z,?_,?_,?_⟩
  · apply Submodule.mem_sup.mpr
    refine ⟨paramVec (z - prod g v),hlift _ hzv,paramVec (prod g v),?_,?_⟩
    · exact Submodule.mem_map.mpr ⟨paramVec v,Submodule.mem_comap.mpr
        (by rw [lift_prod]; exact hlift _ hv),lift_prod g v⟩
    · funext j
      simp [paramVec]
  · simp [paramVec,z]
  · intro j hj
    simp [paramVec,z,Pi.single_eq_of_ne (show j ≠ i by omega)]

private theorem safe_reaches {S : Submodule K (V n K)} {f g : V n K} {b : Fin n}
    (hf : AtOrder f t) (hg : AtOrder g b.val) (hs : S ≤ tail n K t) (hb : t < b.val)
    (hp : SafeShift (Pivot S) u (b.val-t)) : Reaches S f g u := by
  apply reach_pivots
  intro j hj
  by_cases h : Pivot S j
  · obtain ⟨y,hy,ho⟩ := h
    exact ⟨y,Submodule.mem_sup_left hy,ho⟩
  obtain ⟨i,hi,he⟩ := hp j hj h
  exact shifted_pivot hf hg hs hi (by omega)

private theorem short_reaches {X S : Submodule K (V n K)} {f : V n K}
    (hn : 2*R ≤ n+d) (ht : t ≤ R) (hf : AtOrder f t)
    (hx : n-R ≤ finrank K X) (hs : n-R ≤ finrank K S)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (hu : t-d ≤ 1) :
    ∃ g ∈ X, Reaches S f g (t-d) := by
  by_cases h : t ≤ d
  · apply reaches_of_no_missing
    rintro ⟨j,hj⟩
    have := (mem_topMissing.mp hj).1
    omega
  have htn : t ≤ n := by obtain ⟨i,rfl,_⟩ := hf.2; omega
  have ha := topMissing_rank htn hx'
  have hb := topMissing_rank htn hs'
  refine single_missing (by omega) ht hf hs' (by omega) (by omega) ?_
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  have := (mem_topMissing.mp hi).1
  have := (mem_topMissing.mp hj).1
  omega

private theorem duo_target
    {X S : Submodule K (V n K)} {S' : Submodule (RatFunc K) (V n (RatFunc K))} {f : V n K}
    (hn : 2*R ≤ n+d) (hc : DuoCriterion n R d K)
    (ht : t ≤ R) (hf : AtOrder f t) (hx : n-R ≤ finrank K X) (hs : n-R ≤ finrank K S)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (htie : PreferMissing X S t)
    (hlift : ∀ v ∈ S, paramVec v ∈ S') :
    ∃ g ∈ X, ∃ g' ∈ X, Reaches S' (paramVec f) (lineVec g g') (t-d) := by
  have single {g : V n K} (hg : g ∈ X) (h : Reaches S f g (t-d)) :
      ∃ a ∈ X, ∃ b ∈ X, Reaches S' (paramVec f) (lineVec a b) (t-d) := by
    refine ⟨g,hg,0,X.zero_mem,?_⟩
    rw [show lineVec g 0 = paramVec g by funext i; simp [lineVec,paramVec]]
    exact lift_reaches hlift h
  by_cases hu : t-d ≤ 1
  · obtain ⟨g,hg,h⟩ := short_reaches hn ht hf hx hs hx' hs' hu
    exact single hg h
  rcases hc ht (by omega) hx hs hx' hs' htie with ⟨i,hi,hti,hp⟩|⟨i,j,hi,hj,hti,hij,hp⟩
  · obtain ⟨g,hg,hgi⟩ := pivot_order.mp hi
    exact single hg (safe_reaches hf hgi hs' hti hp)
  · obtain ⟨g,hg,hgi⟩ := pivot_order.mp hi
    obtain ⟨g',hg',hgj⟩ := pivot_order.mp hj
    refine ⟨g,hg,g',hg',pair_reaches (a:=i.val-t) (b:=j.val-t) hs' hf ?_ ?_ (by omega) hlift hp⟩
    · rwa [Nat.add_sub_of_le hti.le]
    · rwa [Nat.add_sub_of_le (hti.trans hij).le]

variable [NeZero n]

/-- The two targets may use different pairs. Their pencil uses a second
indeterminate over the field of the first. -/
private theorem duo_preferred {A B : Table n K}
    (hn : 2*R ≤ n+d) (hc : DuoCriterion n R d K) (hs : Splits A B)
    (h₁ : (flat A).rank ≤ R) (h₂ : (flat (turn A)).rank ≤ R)
    (h₃ : (flat (turn (turn A))).rank ≤ R) (ha : Preferred A) :
    DuoParam (n-d) B := by
  obtain ⟨t,f,hf,ho,hx',hy',hz',hxy,hxz⟩ := ha
  have hdim (T : Table n K) (hr : (flat T).rank ≤ R) : n-R ≤ finrank K (null T) := by
    have := null_size T
    omega
  have hx := hdim _ h₁
  have htn : t ≤ n := by obtain ⟨i,rfl,_⟩ := ho.2; omega
  have ht : t ≤ R := by
    have hm := Submodule.finrank_mono hx'
    rw [tail_rank _ htn] at hm
    omega
  obtain ⟨g,hg,g',hg',hy⟩ := duo_target hn hc ht ho hx (hdim _ h₂) hx' hy' hxy
    (fun _ h => lift_null h)
  obtain ⟨h,hh,h',hh',hz⟩ := duo_target hn hc ht ho hx (hdim _ h₃) hx' hz' hxz
    (fun _ h => lift_null h)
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

/-- A pivot criterion for every preferred pair yields a cyclic rank test. -/
theorem duo_test (hr : R < n) (hn : 2*R ≤ n+d)
    (hc : DuoCriterion n R d K) : DuoTest n R (n-d) K := by
  intro A B hs h₁ h₂ h₃
  rcases preferred_of_three hr h₁ with h|h|h
  · exact .inl (duo_preferred hn hc hs h₁ h₂ h₃ h)
  · exact .inr (.inl (duo_preferred hn hc hs.turn h₂ h₃ h₁ h))
  · exact .inr (.inr (duo_preferred hn hc hs.turn.turn h₃ h₁ h₂ h))

end TongWorld.ArithmeticCuts.Pencil
