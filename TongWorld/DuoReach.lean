import TongWorld.DuoRule
import Mathlib.FieldTheory.RatFunc.Degree

/-! # Reaching a suffix by combining two shifts -/

namespace TongWorld.ArithmeticCuts.Pencil

open TriCut Module Finset

variable {n t u a b c d s : ℕ} {K : Type*} [Field K] {M : ℤ}

theorem lift_prod (f v : V n K) :
    prod (paramVec f) (paramVec v) = paramVec (prod f v) := by
  funext i
  simp only [paramVec,prod_apply,map_sum,apply_ite RatFunc.C,map_mul,map_zero]

/-- A coefficient of degree e in position i has weight d*e+i.
Zero lies strictly below every weight. -/
private def Below (d : ℕ) (M : ℤ) (i : ℕ) (x : RatFunc K) : Prop :=
  x = 0 ∨ (d : ℤ) * x.intDegree + i < M

private theorem below_add {x y : RatFunc K}
    (hx : Below d M s x) (hy : Below d M s y) : Below d M s (x+y) := by
  rcases hx with rfl|hx
  · rwa [zero_add]
  by_cases hy' : y = 0
  · rw [hy',add_zero]
    exact .inr hx
  by_cases he : x+y = 0
  · exact .inl he
  have h := mul_le_mul_of_nonneg_left (RatFunc.intDegree_add_le hy' he) (Int.natCast_nonneg d)
  have hy'' := hy.resolve_left hy'
  right
  rcases le_total x.intDegree y.intDegree with hxy|hxy
  · rw [max_eq_right hxy] at h
    omega
  · rw [max_eq_left hxy] at h
    omega

private theorem below_sum (P : Finset (Fin n)) (f : Fin n → RatFunc K)
    (hf : ∀ i ∈ P, Below d M s (f i)) : Below d M s (∑ i ∈ P, f i) := by
  induction P using Finset.induction_on with
  | empty => exact .inl sum_empty
  | @insert i P hi ih =>
    rw [sum_insert hi]
    exact below_add (hf i (mem_insert_self _ _))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private theorem below_edge (hab : a < b) (i : ℕ) {x y : RatFunc K}
    (h : x + RatFunc.X*y = 0) :
    Below (b-a) M (i+a) x ↔ Below (b-a) M (i+b) y := by
  rw [eq_neg_of_add_eq_zero_left h]
  by_cases hy : y = 0
  · simp [Below,hy]
  have hn : RatFunc.X * y ≠ 0 := mul_ne_zero RatFunc.X_ne_zero hy
  simp only [Below,neg_eq_zero,hn,hy,false_or,RatFunc.intDegree_neg,
    RatFunc.intDegree_mul RatFunc.X_ne_zero hy,RatFunc.intDegree_X,mul_add,mul_one]
  omega

private abbrev Functional (n : ℕ) (K : Type*) [Field K] :=
  Dual (RatFunc K) (V n (RatFunc K))

private noncomputable def coeff (ψ : Functional n K) (i : Fin n) : RatFunc K := ψ (Pi.single i 1)

private theorem eval_coords {F : Type*} [Field F] (ψ : Dual F (V n F)) (x : V n F) :
    ψ x = ∑ i, x i * ψ (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : V n F) := by
    funext j
    rw [sum_apply,sum_eq_single_of_mem j (mem_univ _)]
    · simp
    intro i _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  conv_lhs => rw [hx]
  simp only [map_sum,map_smul,smul_eq_mul]

private theorem eval_coeff (ψ : Functional n K) (x : V n (RatFunc K)) :
    ψ x = ∑ i, x i * coeff ψ i := eval_coords ψ x

private def Peak (ψ : Functional n K) (c d : ℕ) (M : ℤ) (j : ℕ) : Prop :=
  c ≤ j ∧ ∃ i : Fin n, i.val = j ∧ coeff ψ i ≠ 0 ∧
    (d : ℤ) * (coeff ψ i).intDegree + i.val = M

/-- For a vector over the ground field whose leading term is in position s,
only that term can attain weight M when all terms are measured at position s.
The same statement covers a shift past the last coordinate. -/
private theorem peak_iff (ψ : Functional n K)
    (hm : ∀ i : Fin n, c ≤ i.val → coeff ψ i ≠ 0 →
      (d : ℤ) * (coeff ψ i).intDegree + i.val ≤ M)
    (hcs : c ≤ s) {v : V n K} (hv : v ∈ tail n K s)
    (hlead : ∀ i : Fin n, i.val = s → v i ≠ 0) :
    Peak ψ c d M s ↔ ¬ Below d M s (ψ (paramVec v)) := by
  let term (i : Fin n) := RatFunc.C (v i) * coeff ψ i
  have he : ψ (paramVec v) = ∑ i, term i := eval_coeff ψ _
  have small (i : Fin n) (hi : i.val = s → ¬ Peak ψ c d M s) : Below d M s (term i) := by
    by_cases h : term i = 0
    · exact .inl h
    have hv' : RatFunc.C (v i) ≠ 0 := left_ne_zero_of_mul h
    have hn : coeff ψ i ≠ 0 := right_ne_zero_of_mul h
    have hs : s ≤ i.val := le_of_not_gt fun hlt =>
      hv' (by rw [hv i hlt,map_zero])
    have hmax := hm i (hcs.trans hs) hn
    right
    unfold term
    rw [RatFunc.intDegree_mul hv' hn,RatFunc.intDegree_C,zero_add]
    by_contra! hh
    exact hi (by omega) ⟨hcs,i,by omega,hn,by omega⟩
  rw [he]
  constructor
  · rintro ⟨_,i,hi,hn,hw⟩ h
    have hrest : Below d M s (∑ j ∈ univ.erase i, term j) :=
      below_sum _ _ fun j hj => small j (fun he' => False.elim
        ((mem_erase.mp hj).1 (Fin.ext (he'.trans hi.symm))))
    have hneg : Below d M s (-(∑ j ∈ univ.erase i, term j)) := by
      simpa only [Below,neg_eq_zero,RatFunc.intDegree_neg] using hrest
    rw [← add_sum_erase _ term (mem_univ i)] at h
    have hh := below_add h hneg
    rw [add_neg_cancel_right] at hh
    have hv' : RatFunc.C (v i) ≠ 0 := (map_ne_zero RatFunc.C).mpr (hlead i hi)
    rcases hh with hz|hl
    · exact mul_ne_zero hv' hn hz
    · unfold term at hl
      rw [RatFunc.intDegree_mul hv' hn,RatFunc.intDegree_C,zero_add] at hl
      omega
  · intro h
    by_contra hn
    exact h (below_sum _ _ fun i _ => small i (fun _ => hn))

private theorem shift_prod {f g v : V n K} {i : Fin n} (hf : AtOrder f t)
    (hg : AtOrder g (t+a)) (hv : AtOrder (prod f v) i.val) :
    prod g v ∈ tail n K (i.val+a) ∧
      ∀ j : Fin n, j.val = i.val+a → prod g v j ≠ 0 := by
  obtain ⟨l,hl,hl'⟩ := hv.2
  have hv' : v ≠ 0 := by
    rintro rfl
    exact hl' (by rw [map_zero]; rfl)
  obtain ⟨s,hs⟩ := some_order hv'
  have hle : t+s ≤ i.val := le_of_not_gt fun h =>
    hl' (prod_tail hf.1 hs.1 l (by omega))
  obtain ⟨m,hm,hm'⟩ := (prod_order hf hs (by omega)).2
  have hge : i.val ≤ t+s := le_of_not_gt fun h => hm' (hv.1 m (by omega))
  rw [show i.val+a = t+a+s by omega]
  refine ⟨prod_tail hg.1 hs.1,fun j hj => ?_⟩
  obtain ⟨k,hk,hk'⟩ := (prod_order hg hs (by omega)).2
  rwa [show j = k by omega]

private theorem eval_line_product {L : Type*} [Field L] (ψ : Dual L (V n L))
    (x : L) (p q v : V n L) :
    ψ (prod (fun i => p i + x*q i) v) = ψ (prod p v) + x*ψ (prod q v) := by
  change ψ (prod (p + x • q) v) = _
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]

private theorem line_product (ψ : Functional n K) (ga gb v : V n K) :
    ψ (prod (lineVec ga gb) (paramVec v)) =
      ψ (paramVec (prod ga v)) + RatFunc.X * ψ (paramVec (prod gb v)) := by
  rw [← lift_prod,← lift_prod]
  exact eval_line_product ψ RatFunc.X (paramVec ga) (paramVec gb) (paramVec v)

/-- A separating functional would have a nonempty set of positions of
maximal weight in the suffix. This set avoids every pivot and is closed
under both directions of the shift pairs, contrary to safety. -/
theorem pair_reaches {f ga gb : V n K} {S : Submodule K (V n K)}
    {S' : Submodule (RatFunc K) (V n (RatFunc K))}
    (hs : S ≤ tail n K t) (hf : AtOrder f t) (ha : AtOrder ga (t+a))
    (hb : AtOrder gb (t+b)) (hab : a < b)
    (hlift : ∀ v ∈ S, paramVec v ∈ S') (hp : SafePair (Pivot S) u a b) :
    Reaches S' (paramVec f) (lineVec ga gb) u := by
  classical
  intro z hz
  let D := S'.comap (prod (paramVec f))
  let U := S' ⊔ D.map (prod (lineVec ga gb))
  have hmem : z ∈ U := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U z).mp
    intro ψ hψ
    have hzero := (Submodule.mem_dualAnnihilator _).mp hψ
    by_contra hne
    obtain ⟨c,hc,hp⟩ := hp
    rw [eval_coeff] at hne
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hne
    have hi' : c ≤ i.val := by
      by_contra! h
      exact hi (by rw [hz i (by omega),zero_mul])
    let T := univ.filter (fun i : Fin n => c ≤ i.val ∧ coeff ψ i ≠ 0)
    let w (i : Fin n) := ((b-a : ℕ) : ℤ) * (coeff ψ i).intDegree + i.val
    have hT : i ∈ T :=
      mem_filter.mpr ⟨mem_univ _,hi',right_ne_zero_of_mul hi⟩
    obtain ⟨j,hj,hmax⟩ := exists_max_image T w ⟨i,hT⟩
    have hj' := (mem_filter.mp hj).2
    have hm (k : Fin n) (hk : c ≤ k.val) (he : coeff ψ k ≠ 0) :
        ((b-a : ℕ) : ℤ) * (coeff ψ k).intDegree + k.val ≤ w j :=
      hmax k (mem_filter.mpr ⟨mem_univ _,hk,he⟩)
    refine hp (Peak ψ c (b-a) (w j)) ?_ ?_ ?_ j.val
      ⟨hj'.1,j,rfl,hj'.2,rfl⟩
    · rintro k ⟨hk,l,rfl,_⟩
      exact ⟨hk,l.isLt⟩
    · intro k hk hpk
      obtain ⟨y,hy,ho⟩ := pivot_order.mp hk
      have hy' : ∀ i : Fin n, i.val = k.val → y i ≠ 0 := by
        obtain ⟨l,hl,hl'⟩ := ho.2
        intro i hi
        rwa [show i = l by omega]
      apply (peak_iff ψ hm hpk.1 ho.1 hy').mp hpk
      exact .inl (hzero _ (Submodule.mem_sup_left (hlift y hy)))
    · intro k hk hka _
      obtain ⟨y,hy,ho⟩ := pivot_order.mp hk
      have hr : y ∈ LinearMap.range (prod f) := by rw [prod_range hf]; exact hs hy
      obtain ⟨v,rfl⟩ := hr
      have hv : paramVec v ∈ D := by
        change prod (paramVec f) (paramVec v) ∈ S'
        rw [lift_prod]
        exact hlift _ hy
      have he : ψ (prod (lineVec ga gb) (paramVec v)) = 0 :=
        hzero _ (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨_,hv,rfl⟩))
      rw [line_product] at he
      have h₁ := shift_prod hf ha ho
      have h₂ := shift_prod hf hb ho
      rw [peak_iff ψ hm hka h₁.1 h₁.2,peak_iff ψ hm (by omega : c ≤ k.val+b) h₂.1 h₂.2]
      exact not_congr (below_edge hab k.val he)
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
  exact ⟨v,hv,by rwa [← he,add_sub_cancel_right]⟩

end TongWorld.ArithmeticCuts.Pencil
