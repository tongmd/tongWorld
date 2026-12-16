import TongWorld.PencilTrim
import TongWorld.MiddlePivot

/-! # Reaching the top ideal for one target by normalized dual counting -/

namespace TongWorld.ArithmeticCuts.Pencil

open Module Finset

variable {n R t u : ℕ} {K : Type*} [Field K]
    {S : Submodule K (V n K)} {f : V n K}

private def coord (a : Dual K (V n K)) (i : Fin n) : K := a (Pi.single i 1)

private theorem eval_coords (a : Dual K (V n K)) (x : V n K) :
    a x = ∑ i, x i * coord a i := by
  have he : x = ∑ i, x i • (Pi.single i 1 : V n K) := by
    funext j
    rw [sum_apply, sum_eq_single_of_mem j (mem_univ _)]
    · simp
    intro i _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, coord]

/-- The last nonzero coordinate of a separating functional is a missing
order. Trimming forces all its coordinates below t to vanish. -/
private theorem last_coord (a : Dual K (V n K)) (ha : a ∈ (trim S t).dualAnnihilator)
    {x : V n K} (hx : x ∈ tail n K (n-u)) (he : a x ≠ 0) :
    ∃ j ∈ topMissing S u, t ≤ j.val ∧ coord a j ≠ 0 ∧
      ∀ i : Fin n, j < i → coord a i = 0 := by
  classical
  rw [eval_coords] at he
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero he
  have hb' : n-u ≤ b.val := by
    by_contra! h
    exact hb (by rw [hx b h, zero_mul])
  let T := univ.filter (fun i => coord a i ≠ 0)
  have hbt : b ∈ T := mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul hb⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image T id ⟨b,hbt⟩
  have hj' := (mem_filter.mp hj).2
  have hbj : b ≤ j := hmax b hbt
  have hz (i : Fin n) (hi : j < i) : coord a i = 0 := by
    by_contra he
    exact (not_le_of_gt hi) (hmax i (mem_filter.mpr ⟨mem_univ _,he⟩))
  have hv := (Submodule.mem_dualAnnihilator _).mp ha
  have hlt : t ≤ j.val := by
    by_contra! h
    apply hj'
    apply hv
    change (fun i => if i.val < t then 0 else (Pi.single j 1 : V n K) i) ∈ S
    have hh : (fun i : Fin n => if i.val < t then 0 else (Pi.single j 1 : V n K) i) = 0 := by
      funext i
      split
      · rfl
      exact Pi.single_eq_of_ne (by omega : i ≠ j) _
    rw [hh]
    exact S.zero_mem
  refine ⟨j,mem_topMissing.mpr ⟨by omega,?_⟩,hlt,hj',hz⟩
  rintro ⟨y,hy,hn,hy'⟩
  have hm : y ∈ tail n K t := fun i hi => hy' i (by omega)
  have h0 := hv y ((mem_trim S hm).mpr hy)
  rw [eval_coords, sum_eq_single_of_mem j (mem_univ _)] at h0
  · exact (mul_ne_zero hn hj') h0
  intro i _ hi
  rcases lt_or_gt_of_ne hi with h|h
  · rw [hy' i h,zero_mul]
  · rw [hz i h,mul_zero]

private noncomputable def before (S : Submodule K (V n K)) (t : ℕ) (j : Fin n) :=
  (topMissing S (n-t)).filter (fun i => i < j)

private def NormalAt (S : Submodule K (V n K)) (t : ℕ) (j : Fin n)
    (a : Dual K (V n K)) : Prop :=
  a ∈ (trim S t).dualAnnihilator ∧ coord a j = 1 ∧ ∀ i : Fin n, j < i → coord a i = 0

private theorem normal_inj {j : Fin n} {a b : Dual K (V n K)}
    (ha : NormalAt S t j a) (hb : NormalAt S t j b)
    (he : ∀ i ∈ before S t j, coord a i = coord b i) : a = b := by
  apply LinearMap.ext
  intro x
  by_contra h
  have hn : (a-b) x ≠ 0 := sub_ne_zero.mpr h
  have hx : x ∈ tail n K (n-n) := fun i hi => by omega
  obtain ⟨i,hi,ht,hn',_⟩ := last_coord (u:=n) (a-b)
    ((trim S t).dualAnnihilator.sub_mem ha.1 hb.1) hx hn
  apply hn'
  change coord a i - coord b i = 0
  apply sub_eq_zero.mpr
  rcases lt_trichotomy i j with h|rfl|h
  · exact he i (mem_filter.mpr ⟨mem_topMissing.mpr
      ⟨by omega,(mem_topMissing.mp hi).2⟩,h⟩)
  · exact ha.2.1.trans hb.2.1.symm
  · exact (ha.2.2 i h).trans (hb.2.2 i h).symm

private theorem before_bound (hs : n ≤ finrank K S + R) (hs' : S ≤ tail n K t)
    (ht : t+u ≤ n) {j : Fin n} (hj : j ∈ topMissing S u) :
    (before S t j).card + (n-1-j.val) + (topMissing S u).card + 1 ≤ R-t + u := by
  have hsub : before S t j ∪ topMissing S u ⊆ topMissing S (n-t) := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨hl,hp⟩ := mem_topMissing.mp h
    exact mem_topMissing.mpr ⟨by omega,hp⟩
  have hi : ((before S t j ∩ topMissing S u).image Fin.val) ⊆ Ico (n-u) j.val := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact mem_Ico.mpr ⟨(mem_topMissing.mp hb).1,(mem_filter.mp ha).2⟩
  have hc := card_le_card hi
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at hc
  have := (mem_topMissing.mp hj).1
  have hn := topMissing_rank (by omega : t ≤ n) hs'
  have hu := card_le_card hsub
  have hx := card_union_add_card_inter (before S t j) (topMissing S u)
  omega

private def pairMap (a : Dual K (V n K)) : V n K →ₗ[K] Dual K (V n K) where
  toFun g := a.comp (prod g)
  map_add' g h := by
    apply LinearMap.ext
    intro x
    simp
  map_smul' c g := by
    apply LinearMap.ext
    intro x
    simp

/-- A nonzero coordinate at j bounds the kernel of the multiplication pairing. -/
private theorem pair_bound {a : Dual K (V n K)} {j : Fin n} (ha : coord a j ≠ 0) :
    finrank K (LinearMap.ker (pairMap a)) ≤ n-1-j.val := by
  have hsub : LinearMap.ker (pairMap a) ≤ tail n K (j.val+1) := by
    intro g hg
    by_cases h : g = 0
    · rw [h]
      exact Submodule.zero_mem _
    obtain ⟨l,hl⟩ := some_order h
    by_cases hle : l ≤ j.val
    · have hr : (Pi.single j 1 : V n K) ∈ LinearMap.range (prod g) := by
        rw [prod_range hl]
        intro i hi
        exact Pi.single_eq_of_ne (by omega : i ≠ j) _
      obtain ⟨x,hx⟩ := hr
      apply False.elim
      apply ha
      unfold coord
      rw [← hx]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hg) x
    exact tail_anti (by omega : j.val+1 ≤ l) hl.1
  have h := Submodule.finrank_mono hsub
  rw [tail_rank _ (by omega)] at h
  omega

private def forbidden (S : Submodule K (V n K)) (f : V n K) (a : Dual K (V n K)) :=
  (S.comap (prod f)).dualAnnihilator.comap (pairMap a)

private theorem forbidden_rank (hs : n ≤ finrank K S + R) (hs' : S ≤ tail n K t)
    (hf : AtOrder f t) {a : Dual K (V n K)} {j : Fin n} (ha : NormalAt S t j a) :
    finrank K (forbidden S f a) ≤ R-t + (n-1-j.val) := by
  have ht : t ≤ n := by obtain ⟨i,rfl,_⟩ := hf.2; omega
  have hd := preimage_rank (prod f) S
  rw [prod_range hf,inf_eq_right.mpr hs',prod_kernel hf,tail_rank _ (by omega)] at hd
  have hu := Subspace.finrank_add_finrank_dualAnnihilator_eq (S.comap (prod f))
  rw [show finrank K (V n K) = n by simp [V]] at hu
  have hb := pair_bound (ne_zero_of_eq_one ha.2.1)
  unfold forbidden
  rw [preimage_rank]
  have he := Submodule.finrank_mono
    (inf_le_right : LinearMap.range (pairMap a) ⊓ (S.comap (prod f)).dualAnnihilator ≤
      (S.comap (prod f)).dualAnnihilator)
  omega

private theorem reaches_of_avoid {g : V n K} (hg : g ∈ tail n K t) (ht : t+u ≤ n)
    (h : ∀ j ∈ topMissing S u, ∀ a, NormalAt S t j a → g ∉ forbidden S f a) :
    Reaches S f g u := by
  intro z hz
  let D := S.comap (prod f)
  let U := trim S t ⊔ D.map (prod g)
  have hmem : z ∈ U := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U z).mp
    intro a ha
    have hv := (Submodule.mem_dualAnnihilator _).mp ha
    have hA : a ∈ (trim S t).dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr
      (fun y hy => hv y ((show trim S t ≤ U from le_sup_left) hy))
    by_contra hne
    obtain ⟨j,hj,_,hc,hl⟩ := last_coord a hA hz hne
    let c := (coord a j)⁻¹
    have hnorm : NormalAt S t j (c • a) := by
      refine ⟨(trim S t).dualAnnihilator.smul_mem c hA,?_,fun i hi => ?_⟩
      · change c * coord a j = 1
        exact inv_mul_cancel₀ hc
      change c * coord a i = 0
      rw [hl i hi,mul_zero]
    apply h j hj _ hnorm
    change pairMap (c • a) g ∈ D.dualAnnihilator
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv'
    change c * a (prod g v) = 0
    exact mul_eq_zero_of_right _ (hv _ ((show D.map (prod g) ≤ U from le_sup_right)
      (Submodule.mem_map.mpr ⟨v,hv',rfl⟩)))
  obtain ⟨w,hw,v,hv,he⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hv
  have hgb : prod g b ∈ tail n K t := by
    have h₀ : b ∈ tail n K 0 := fun _ hi => by omega
    simpa only [Nat.add_zero] using prod_tail hg h₀
  refine ⟨b,hb,(mem_trim S ((tail n K t).sub_mem (tail_anti (by omega) hz) hgb)).mp ?_⟩
  rw [← he,add_sub_cancel_right]
  exact hw

section
variable [Fintype K] [Fintype (Dual K (V n K))]

open scoped Classical in
private noncomputable def normals (S : Submodule K (V n K)) (t : ℕ) (j : Fin n) :=
  univ.filter (NormalAt S t j)

private theorem normal_count (S : Submodule K (V n K)) (t : ℕ) (j : Fin n) :
    (normals S t j).card ≤ Fintype.card K ^ (before S t j).card := by
  classical
  let ev := fun a : Dual K (V n K) => fun i : ↥(before S t j) => coord a i
  have he : Set.InjOn ev ↑(normals S t j) := by
    intro a ha b hb hab
    apply normal_inj (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact fun i hi => congrFun hab ⟨i,hi⟩
  have h := card_le_card_of_injOn (t:=univ) ev (fun a _ => mem_univ (ev a)) he
  rwa [card_univ,Fintype.card_fun,Fintype.card_coe] at h

open scoped Classical in
private noncomputable def vectors (W : Submodule K (V n K)) : Finset (V n K) :=
  univ.filter (fun x => x ∈ W)

omit [Fintype (Dual K (V n K))] in
private theorem vectors_card (W : Submodule K (V n K)) :
    (vectors W).card = Fintype.card K ^ finrank K W := by
  classical
  let v : W → V n K := Subtype.val
  have he : vectors W = univ.image v := by
    ext x
    rw [vectors,mem_filter,mem_image]
    constructor
    · exact fun h => ⟨⟨x,h.2⟩,mem_univ _,rfl⟩
    rintro ⟨y,_,rfl⟩
    exact ⟨mem_univ _,y.property⟩
  rw [he,card_image_of_injective _ (show Function.Injective v from Subtype.val_injective),
    card_univ,Module.card_eq_pow_finrank (K:=K) (V:=W)]

open scoped Classical in
private noncomputable def pool (S : Submodule K (V n K)) (f : V n K) (t : ℕ) (j : Fin n) :=
  (normals S t j).biUnion fun a => (vectors (forbidden S f a)).erase 0

/-- Remove the common zero vector before taking the unions. This gives
strictness even if the binary counting inequality is an equality. -/
private theorem pool_count (hs : n ≤ finrank K S + R) (hs' : S ≤ tail n K t)
    (hf : AtOrder f t) (ht : t+u ≤ n) {j : Fin n} (hj : j ∈ topMissing S u) :
    (pool S f t j).card < Fintype.card K ^ (2*(R-t)+u-(topMissing S u).card-1) := by
  classical
  let p := Fintype.card K
  let b := R-t + (n-1-j.val)
  let a := (before S t j).card
  have hp : 0 < p := Fintype.card_pos
  have ha : 0 < p^a := pow_pos hp _
  have hb : 0 < p^b := pow_pos hp _
  have hj' := before_bound hs hs' ht hj
  have hle : a+b ≤ 2*(R-t)+u-(topMissing S u).card-1 := by unfold a b; omega
  unfold pool
  refine lt_of_le_of_lt (card_biUnion_le_card_mul _ _ (p^b-1) ?_) ?_
  · intro x hx
    have hnorm : NormalAt S t j x := (mem_filter.mp hx).2
    have h₀ : (0 : V n K) ∈ vectors (forbidden S f x) :=
      mem_filter.mpr ⟨mem_univ _,Submodule.zero_mem _⟩
    rw [card_erase_of_mem h₀,vectors_card]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right hp (forbidden_rank hs hs' hf hnorm)) _
  refine lt_of_le_of_lt
    (Nat.mul_le_mul_right (p^b-1) (normal_count S t j)) ?_
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show p^b-1 < p^b by omega) ha) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right hp hle

open scoped Classical in
private theorem forbidden_count (hs : n ≤ finrank K S + R) (hs' : S ≤ tail n K t)
    (hf : AtOrder f t) (ht : t+u ≤ n) (hh : 2 ≤ (topMissing S u).card)
    (hu : 3 ≤ u) :
    (insert (0 : V n K) ((topMissing S u).biUnion (pool S f t))).card <
      Fintype.card K ^ (2*(R-t)+u-2) := by
  classical
  let p := Fintype.card K
  let h := (topMissing S u).card
  let e := 2*(R-t)+u-h-1
  have hp : 2 ≤ p := Fintype.one_lt_card
  have hh' : 2 ≤ h := hh
  have hhq : h ≤ R-t := by
    have hsub : topMissing S u ⊆ topMissing S (n-t) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_topMissing.mp hi
      exact mem_topMissing.mpr ⟨by omega,h₂⟩
    have hc := card_le_card hsub
    have hv := topMissing_rank (by omega : t ≤ n) hs'
    unfold h
    omega
  have hhpow : h ≤ p^(h-1) := by
    have ht' := Nat.lt_two_pow_self (n:=h-1)
    exact (show h ≤ 2^(h-1) by omega).trans (Nat.pow_le_pow_left hp _)
  have hmul : h * p^e ≤ p^(2*(R-t)+u-2) := by
    refine (Nat.mul_le_mul_right _ hhpow).trans ?_
    rw [← pow_add,show h-1+e = 2*(R-t)+u-2 by unfold e; omega]
  have hb := card_biUnion_le_card_mul (topMissing S u) (pool S f t) (p^e-1)
    (fun j hj => Nat.le_sub_one_of_lt (pool_count hs hs' hf ht hj))
  refine lt_of_le_of_lt (card_insert_le _ _) ?_
  refine lt_of_le_of_lt (Nat.add_le_add_right hb 1) ?_
  change h * (p^e-1) + 1 < p^(2*(R-t)+u-2)
  rw [Nat.mul_sub_left_distrib,mul_one]
  have hd' : 2 ≤ p^(2*(R-t)+u-2) :=
    hp.trans (Nat.le_self_pow (by omega) _)
  omega

end

/-- A single target with at least two missing top orders is reached by
some multiplier in X. Only the top u output coefficients are prescribed. -/
theorem count_target_extended [Fintype K] (X S : Submodule K (V n K))
    (hx : n ≤ finrank K X + R) (hs : n ≤ finrank K S + R)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (hf : AtOrder f t)
    (hu : 3 ≤ u) (ht : t+u ≤ n)
    (hb : 2*(R-t)+u-2 ≤ n-R) (hh : 2 ≤ (topMissing S u).card) :
    ∃ g ∈ X, Reaches S f g u := by
  classical
  letI : Fintype (Dual K (V n K)) := Fintype.ofInjective
    (fun a : Dual K (V n K) => (a : V n K → K)) DFunLike.coe_injective
  have hlt := (forbidden_count hs hs' hf ht hh hu).trans_le
    (Nat.pow_le_pow_right Fintype.card_pos (show 2*(R-t)+u-2 ≤ finrank K X by omega))
  rw [← vectors_card] at hlt
  obtain ⟨g,hg,hout⟩ := exists_mem_not_mem_of_card_lt_card hlt
  have hg' : g ∈ X := (mem_filter.mp hg).2
  refine ⟨g,hg',reaches_of_avoid (hx' hg') ht ?_⟩
  intro j hj a ha hbad
  have hne : g ≠ 0 := fun he => hout (mem_insert.mpr (.inl he))
  apply hout
  exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨j,hj,
    mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,
      mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩⟩⟩))

theorem count_target [Fintype K] (X S : Submodule K (V n K))
    (hx : n ≤ finrank K X + R) (hs : n ≤ finrank K S + R)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (hf : AtOrder f t)
    (hut : u ≤ t) (hu : 3 ≤ u) (hn : 2*R ≤ n)
    (hb : 2*(R-t)+u-2 ≤ n-R) (hh : 2 ≤ (topMissing S u).card) :
    ∃ g ∈ X, Reaches S f g u := by
  have ht : t ≤ n := by obtain ⟨i,rfl,_⟩ := hf.2; omega
  have := topMissing_rank ht hx'
  exact count_target_extended X S hx hs hx' hs' hf hu (by omega) hb hh

end TongWorld.ArithmeticCuts.Pencil
