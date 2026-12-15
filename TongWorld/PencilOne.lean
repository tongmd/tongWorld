import TongWorld.PencilPair
import Mathlib.Order.Interval.Finset.Nat

/-! # Complementary orders when the first multiplier has order one -/

namespace TongWorld.ArithmeticCuts.Pencil
open Module Finset

variable {n R : ℕ} {K : Type*} [Field K] {f g : V n K}

private theorem missing_pos (S : Submodule K (V n K))
    (hs : n ≤ finrank K S + R) (hs' : S ≤ tail n K 1) (hr : 0 < R) :
    ∃ E : Finset ℕ, E.card < R ∧ ∀ j ∈ Ico 1 n, j ∉ E → ∃ x ∈ S, AtOrder x j := by
  classical
  let T := (Ico 1 n).filter fun j => ∃ x ∈ S, AtOrder x j
  let L : S →ₗ[K] (T → K) := {
    toFun := fun x j => x.val ⟨j.val,(mem_Ico.mp (mem_filter.mp j.property).1).2⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    change x.val = 0
    by_contra hne
    obtain ⟨b,hb⟩ := some_order hne
    obtain ⟨i,hi,hi'⟩ := hb.2
    have hpos : 1 ≤ b := le_of_not_gt fun h => hi' (hs' x.property i (by omega))
    have ht : b ∈ T := mem_filter.mpr
      ⟨mem_Ico.mpr ⟨hpos,by omega⟩,x.val,x.property,hb⟩
    subst b
    exact hi' (congrFun hx ⟨i.val,ht⟩)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,Fintype.card_coe] at hdim
  refine ⟨Ico 1 n \ T,?_,fun j hj he => ?_⟩
  · rw [card_sdiff (show T ⊆ Ico 1 n from filter_subset _ _),Nat.card_Ico]
    omega
  · have ht : j ∈ T := Classical.byContradiction fun h => he (mem_sdiff.mpr ⟨hj,h⟩)
    exact (mem_filter.mp ht).2

private theorem top_smul {w z : V n K} (hw : AtOrder w (n-1))
    (hz : z ∈ tail n K (n-1)) : ∃ a : K, a • w = z := by
  obtain ⟨k,hk,hk'⟩ := hw.2
  refine ⟨z k / w k,?_⟩
  funext l
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases h : l = k
  · subst l
    exact div_mul_cancel₀ _ hk'
  · have hl : l.val < n-1 := by omega
    rw [hw.1 l hl,hz l hl,mul_zero]

private theorem reach_one {b : ℕ} {S : Submodule K (V n K)}
    (hf : AtOrder f 1) (hg : AtOrder g b) (hs : S ≤ tail n K 1)
    (hy : ∃ y ∈ S, AtOrder y (n-b)) : Reaches S f g 1 := by
  obtain ⟨y,hy,ho⟩ := hy
  have hr : y ∈ LinearMap.range (prod f) := by rw [prod_range hf]; exact hs hy
  obtain ⟨u,rfl⟩ := hr
  obtain ⟨i,hi,hne⟩ := ho.2
  have hu : u ≠ 0 := by
    rintro rfl
    exact hne (by rw [map_zero]; rfl)
  obtain ⟨c,hc⟩ := some_order hu
  have hle : 1+c ≤ n-b := le_of_not_gt fun h => hne (prod_tail hf.1 hc.1 i (by omega))
  obtain ⟨j,hj,hj'⟩ := (prod_order hf hc (by omega)).2
  have hge : n-b ≤ 1+c := le_of_not_gt fun h => hj' (ho.1 j (by omega))
  have htop : AtOrder (prod g u) (n-1) := by
    rw [show n-1 = b+c by omega]
    exact prod_order hg hc (by omega)
  intro z hz
  obtain ⟨a,he⟩ := top_smul htop hz
  refine ⟨a • u,by rw [map_smul]; exact S.smul_mem _ hy,?_⟩
  rw [map_smul,he,sub_self]
  exact S.zero_mem

/-- If the target contains the top degree, every multiplier works.
Otherwise this degree is one of the missing orders. For multipliers of
order at least two we can therefore discard one exception. -/
private theorem bad_orders (S : Submodule K (V n K)) (hr : 2 ≤ R)
    (hs : n ≤ finrank K S + R) (hs' : S ≤ tail n K 1) (hf : AtOrder f 1) :
    ∃ E : Finset ℕ, E.card ≤ R-2 ∧
      ∀ b ∈ Ico 2 n, b ∉ E → ∀ g, AtOrder g b → Reaches S f g 1 := by
  obtain ⟨A,ha,hA⟩ := missing_pos S hs hs' (by omega)
  by_cases h : n-1 ∈ A
  · refine ⟨(A.erase (n-1)).image (fun i => n-i),card_image_le.trans ?_,?_⟩
    · rw [card_erase_of_mem h]
      omega
    intro b hb hne g hg
    have hi := mem_Ico.mp hb
    apply reach_one hf hg hs' (hA _ (mem_Ico.mpr (by omega)) ?_)
    intro he
    exact hne (mem_image.mpr ⟨n-b,mem_erase.mpr ⟨by omega,he⟩,by omega⟩)
  · obtain ⟨i,hi,_⟩ := hf.2
    obtain ⟨w,hw,ho⟩ := hA _ (mem_Ico.mpr (by omega)) h
    refine ⟨∅,by simp,?_⟩
    intro b _ _ g _ z hz
    obtain ⟨a,rfl⟩ := top_smul ho hz
    refine ⟨0,by rw [map_zero]; exact S.zero_mem,?_⟩
    rw [map_zero,sub_zero]
    exact S.smul_mem a hw

/-- The orders 2 through n−1 outnumber the exceptions from X and the
two targets even at the endpoint n = 3R−2. -/
theorem pair_one (hr : 2 ≤ R) (hn : 3*R ≤ n+2)
    (X Y Z : Submodule K (V n K)) (hx : n ≤ finrank K X + R)
    (hy : n ≤ finrank K Y + R) (hz : n ≤ finrank K Z + R) (hf : AtOrder f 1)
    (hx' : X ≤ tail n K 1) (hy' : Y ≤ tail n K 1) (hz' : Z ≤ tail n K 1) :
    ∃ g ∈ X, Reaches Y f g 1 ∧ Reaches Z f g 1 := by
  obtain ⟨A,ha,hA⟩ := missing_pos X hx hx' (by omega)
  obtain ⟨B,hb,hB⟩ := bad_orders Y hr hy hy' hf
  obtain ⟨C,hc,hC⟩ := bad_orders Z hr hz hz' hf
  have hcard : (A ∪ (B ∪ C)).card < (Ico 2 n).card := by
    rw [Nat.card_Ico]
    refine (card_union_le _ _).trans_lt ?_
    have hle := card_union_le B C
    omega
  obtain ⟨b,hb',hout⟩ := exists_mem_not_mem_of_card_lt_card hcard
  have hi := mem_Ico.mp hb'
  obtain ⟨g,hg,ho⟩ := hA b (mem_Ico.mpr (by omega)) (fun h => hout (mem_union_left _ h))
  have he : b ∉ B ∪ C := fun h => hout (mem_union_right _ h)
  exact ⟨g,hg,hB b hb' (fun h => he (mem_union_left _ h)) g ho,
    hC b hb' (fun h => he (mem_union_right _ h)) g ho⟩

end TongWorld.ArithmeticCuts.Pencil
