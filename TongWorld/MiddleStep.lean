import TongWorld.MiddlePivot

/-! # Reaching a tail by shifting leading positions -/

namespace TongWorld.ArithmeticCuts.Pencil
open TriCut

variable {n t u : ℕ} {K : Type*} [Field K] {S X : Submodule K (V n K)} {f g : V n K}

/-- Eliminate one leading coefficient at a time, starting from the
assumption that all later coefficients can already be realized. -/
theorem tail_of_pivots {j : ℕ} (hj : j ≤ n) :
    (∀ i : Fin n, j ≤ i.val → Pivot S i) → tail n K j ≤ S := by
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _ x hx
    rw [show x = 0 from funext fun i => hx i i.isLt]
    exact S.zero_mem
  | of_succ j hj ih =>
    intro h x hx
    let i : Fin n := ⟨j,hj⟩
    obtain ⟨y,hy,hne,hz⟩ := h i le_rfl
    have ht : x - (x i / y i) • y ∈ tail n K (j+1) := by
      intro k hk
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      by_cases he : k = i
      · subst k
        rw [div_mul_cancel₀ _ hne,sub_self]
      · have hi : i.val = j := rfl
        rw [hx k (by omega),hz k (by omega),mul_zero,sub_zero]
    have hsub := ih (fun k hk => h k (by omega)) ht
    simpa only [sub_add_cancel] using S.add_mem hsub (S.smul_mem (x i / y i) hy)

private theorem reach_pivots (h : ∀ i : Fin n, n-u ≤ i.val →
    Pivot (S ⊔ (S.comap (prod f)).map (prod g)) i) : Reaches S f g u := by
  intro z hz
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (tail_of_pivots (Nat.sub_le n u) h hz)
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
  exact ⟨v,hv,by rwa [← he,add_sub_cancel_right]⟩

private theorem shifted_pivot {a b j : Fin n} (hf : AtOrder f t) (hg : AtOrder g b.val)
    (hs : S ≤ tail n K t) (ha : Pivot S a) (he : a.val + b.val = j.val + t) :
    Pivot (S ⊔ (S.comap (prod f)).map (prod g)) j := by
  obtain ⟨y,hy,ho⟩ := pivot_order.mp ha
  have hr : y ∈ LinearMap.range (prod f) := by rw [prod_range hf]; exact hs hy
  obtain ⟨v,rfl⟩ := hr
  obtain ⟨i,hi,hne⟩ := ho.2
  have hv : v ≠ 0 := by
    rintro rfl
    exact hne (by rw [map_zero]; rfl)
  obtain ⟨c,hc⟩ := some_order hv
  have hle : t+c ≤ a.val := le_of_not_gt fun h => hne (prod_tail hf.1 hc.1 i (by omega))
  obtain ⟨k,hk,hk'⟩ := (prod_order hf hc (by omega)).2
  have hge : a.val ≤ t+c := le_of_not_gt fun h => hk' (ho.1 k (by omega))
  apply pivot_order.mpr
  refine ⟨prod g v,Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨v,hy,rfl⟩),?_⟩
  rw [show j.val = b.val+c by omega]
  exact prod_order hg hc (by omega)

/-- A source position b displaces every missing position of the target
backwards by b-t to a pivot. The displacements must all stay above t. -/
theorem reaches_of_shift (hf : AtOrder f t) (hs : S ≤ tail n K t)
    (b : Fin n) (hb : t ≤ b.val) (hu : b.val + u ≤ n) (hx : Pivot X b)
    (hd : ∀ j ∈ topMissing S u, ∀ i ∈ topMissing S (n-t), i.val+b.val ≠ j.val+t) :
    ∃ g ∈ X, Reaches S f g u := by
  obtain ⟨g,hg,hb'⟩ := pivot_order.mp hx
  refine ⟨g,hg,reach_pivots ?_⟩
  intro j hj
  by_cases hp : Pivot S j
  · obtain ⟨y,hy,ho⟩ := hp
    exact ⟨y,Submodule.mem_sup_left hy,ho⟩
  let i : Fin n := ⟨j.val+t-b.val,by omega⟩
  have hi : i.val = j.val+t-b.val := rfl
  have hji : i.val + b.val = j.val + t := by omega
  have hpi : Pivot S i := by
    by_contra h
    exact hd j (mem_topMissing.mpr ⟨hj,hp⟩) i (mem_topMissing.mpr ⟨by omega,h⟩) hji
  exact shifted_pivot hf hb' hs hpi hji

theorem reaches_of_no_missing (S X : Submodule K (V n K)) (f : V n K)
    (h : ¬ (topMissing S u).Nonempty) : ∃ g ∈ X, Reaches S f g u := by
  refine ⟨0,X.zero_mem,reach_pivots ?_⟩
  intro j hj
  have hp : Pivot S j := by
    by_contra hp
    exact h ⟨j,mem_topMissing.mpr ⟨hj,hp⟩⟩
  obtain ⟨y,hy,ho⟩ := hp
  exact ⟨y,Submodule.mem_sup_left hy,ho⟩

end TongWorld.ArithmeticCuts.Pencil
