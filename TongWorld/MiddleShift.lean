import TongWorld.MiddleStep

/-! # Choosing a multiplier when at most two top positions must be filled -/

namespace TongWorld.ArithmeticCuts.Pencil
open TriCut Module Finset

variable {n R t u : ℕ} {K : Type*} [Field K] {S X : Submodule K (V n K)} {f : V n K}

private theorem single_missing (hn : R+(R-t)+u ≤ n) (ht : t ≤ R)
    (hf : AtOrder f t) (hs : S ≤ tail n K t)
    (ha : (topMissing X (n-t)).card ≤ R-t) (hb : (topMissing S (n-t)).card ≤ R-t)
    (hone : (topMissing S u).card ≤ 1) :
    ∃ g ∈ X, Reaches S f g u := by
  classical
  by_cases hem : (topMissing S u).Nonempty
  case neg => exact reaches_of_no_missing S X f hem
  obtain ⟨j,hj⟩ := hem
  let A := topMissing X (n-t)
  let B := topMissing S (n-t)
  have hj' : j ∈ B := by
    obtain ⟨hle,hp⟩ := mem_topMissing.mp hj
    exact mem_topMissing.mpr ⟨by omega,hp⟩
  let E := A.image Fin.val ∪ (B.erase j).image (fun i => j.val+t-i.val)
  have hcard : E.card < (Ico (t+1) (n-u+1)).card := by
    rw [Nat.card_Ico]
    refine (card_union_le _ _).trans_lt ((Nat.add_le_add card_image_le card_image_le).trans_lt ?_)
    rw [card_erase_of_mem hj']
    have hp : 0 < B.card := card_pos.mpr ⟨j,hj'⟩
    change A.card ≤ R-t at ha
    change B.card ≤ R-t at hb
    omega
  obtain ⟨b,hb',hne⟩ := exists_mem_not_mem_of_card_lt_card hcard
  have hbi := mem_Ico.mp hb'
  have hu' := (mem_topMissing.mp hj).1
  let p : Fin n := ⟨b,by omega⟩
  have hp : p.val = b := rfl
  have hx : Pivot X p := by
    by_contra h
    have hm : p ∈ A := mem_topMissing.mpr ⟨by omega,h⟩
    exact hne (mem_union_left _ (mem_image.mpr ⟨p,hm,hp⟩))
  refine reaches_of_shift hf hs p (by omega) (by omega) hx ?_
  intro k hk i hi he
  have hkj := card_le_one.mp hone k hk j hj
  subst k
  have hne' : i ≠ j := by omega
  exact hne (mem_union_right _ (mem_image.mpr ⟨i,mem_erase.mpr ⟨hne',hi⟩,by omega⟩))

/-- A missing top pivot in X saves one forbidden position. Otherwise the
tie rule forces t to be missing in S, saving the largest difference. -/
private theorem pair_budget (hn : t+2 ≤ n)
    (ha : (topMissing X (n-t)).card ≤ R-t) (hb : (topMissing S (n-t)).card ≤ R-t)
    (htie : ∀ i j : Fin n, i.val = t → j.val + 1 = n → Pivot S i → ¬ Pivot S j → ¬ Pivot X j)
    {i j l : Fin n} (hi : i ∈ topMissing S (n-t)) (hj : j ∈ topMissing S (n-t))
    (hi' : i.val + 2 = n) (hj' : j.val + 1 = n) (hl : l.val = t) :
    ((topMissing X (n-t)).erase j).card +
      (((topMissing S (n-t)).erase j).erase l).card +
      (((topMissing S (n-t)).erase j).erase i).card + 4 ≤ 3*(R-t) := by
  classical
  have hi'' := mem_erase.mpr (show i ≠ j ∧ i ∈ topMissing S (n-t) from ⟨by omega,hi⟩)
  have he := card_erase_of_mem hj
  have he' := card_erase_of_mem hi''
  have hn' := card_pos.mpr (show ((topMissing S (n-t)).erase j).Nonempty from ⟨i,hi''⟩)
  by_cases hx : j ∈ topMissing X (n-t)
  · have h₀ := card_pos.mpr (show (topMissing X (n-t)).Nonempty from ⟨j,hx⟩)
    have h₁ := card_erase_of_mem hx
    have h₂ := card_erase_le (s:=(topMissing S (n-t)).erase j) (a:=l)
    omega
  · have hl' : l ∈ (topMissing S (n-t)).erase j := by
      refine mem_erase.mpr ⟨by omega,mem_topMissing.mpr ⟨by omega,?_⟩⟩
      intro h
      exact hx (mem_topMissing.mpr ⟨by omega,htie l j hl hj' h (mem_topMissing.mp hj).2⟩)
    have h₁ := card_erase_le (s:=topMissing X (n-t)) (a:=j)
    have h₂ := card_erase_of_mem hl'
    omega

private theorem double_missing (hn : t+2 ≤ n)
    (hd : 2*(R-t) ≤ n-R+1) (htR : t ≤ R)
    (hf : AtOrder f t) (hs : S ≤ tail n K t)
    (ha : (topMissing X (n-t)).card ≤ R-t) (hb : (topMissing S (n-t)).card ≤ R-t)
    (htie : ∀ i j : Fin n, i.val = t → j.val + 1 = n → Pivot S i → ¬ Pivot S j → ¬ Pivot X j)
    {i j : Fin n} (hi : i ∈ topMissing S (n-t)) (hj : j ∈ topMissing S (n-t))
    (hi' : i.val + 2 = n) (hj' : j.val + 1 = n) :
    ∃ g ∈ X, Reaches S f g 2 := by
  classical
  let l : Fin n := ⟨t,by omega⟩
  have hl : l.val = t := rfl
  let A := (topMissing X (n-t)).erase j
  let B := ((topMissing S (n-t)).erase j).erase l
  let C := ((topMissing S (n-t)).erase j).erase i
  let E := A.image Fin.val ∪ B.image (fun a => j.val+t-a.val) ∪ C.image (fun a => i.val+t-a.val)
  have hc : A.card + B.card + C.card + 4 ≤ 3*(R-t) :=
    pair_budget hn ha hb htie hi hj hi' hj' hl
  have hcard : E.card < (Ico (t+1) (n-1)).card := by
    rw [Nat.card_Ico]
    refine (card_union_le _ _).trans_lt ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      card_image_le).trans_lt ?_)
    have hb' := (card_pos.mpr (show (topMissing S (n-t)).Nonempty from ⟨i,hi⟩)).trans_le hb
    omega
  obtain ⟨b,hb',hne⟩ := exists_mem_not_mem_of_card_lt_card hcard
  have hbi := mem_Ico.mp hb'
  let p : Fin n := ⟨b,by omega⟩
  have hp : p.val = b := rfl
  have hx : Pivot X p := by
    by_contra h
    have hm : p ∈ A := mem_erase.mpr ⟨by omega,mem_topMissing.mpr ⟨by omega,h⟩⟩
    exact hne (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨p,hm,hp⟩)))
  refine reaches_of_shift hf hs p (by omega) (by omega) hx ?_
  intro k hk a ha' he
  have hlow := (mem_topMissing.mp hk).1
  by_cases h : k = j
  · have hm : a ∈ B := mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,ha'⟩⟩
    exact hne (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a,hm,by omega⟩)))
  · have hm : a ∈ C := mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,ha'⟩⟩
    exact hne (mem_union_right _ (mem_image.mpr ⟨a,hm,by omega⟩))

/-- One displacement of the first multiplier fills all missing top
positions when at most one is missing or the top interval has length two. -/
theorem shift_reaches_extended (htR : t ≤ R) (hn : R+(R-t)+u ≤ n)
    (hd : 2*(R-t)+2*u-5 ≤ n-R)
    (X S : Submodule K (V n K)) (hf : AtOrder f t)
    (hx : X ≤ tail n K t) (hs : S ≤ tail n K t)
    (hdx : n-R ≤ finrank K X) (hds : n-R ≤ finrank K S)
    (htie : ∀ i j : Fin n, i.val = t → j.val + 1 = n → Pivot S i → ¬ Pivot S j → ¬ Pivot X j)
    (hsmall : (topMissing S u).card ≤ 1 ∨ u ≤ 2) :
    ∃ g ∈ X, Reaches S f g u := by
  have ht : t ≤ n := by omega
  have h₁ := topMissing_rank ht hx
  have h₂ := topMissing_rank ht hs
  have ha : (topMissing X (n-t)).card ≤ R-t := by omega
  have hb : (topMissing S (n-t)).card ≤ R-t := by omega
  by_cases hone : (topMissing S u).card ≤ 1
  · exact single_missing hn htR hf hs ha hb hone
  have hu' := hsmall.resolve_left hone
  obtain ⟨a,ha',b,hb',hne⟩ := one_lt_card.mp (lt_of_not_ge hone)
  have hla := (mem_topMissing.mp ha').1
  have hlb := (mem_topMissing.mp hb').1
  have he : u = 2 := by omega
  subst u
  have ham : a ∈ topMissing S (n-t) := mem_topMissing.mpr ⟨by omega,(mem_topMissing.mp ha').2⟩
  have hbm : b ∈ topMissing S (n-t) := mem_topMissing.mpr ⟨by omega,(mem_topMissing.mp hb').2⟩
  have hpair (i j : Fin n) := double_missing (i:=i) (j:=j) (by omega : t+2 ≤ n)
    (by omega : 2*(R-t) ≤ n-R+1) htR hf hs ha hb htie
  rcases lt_or_gt_of_ne hne with h|h
  · exact hpair a b ham hbm (by omega) (by omega)
  · exact hpair b a hbm ham (by omega) (by omega)

theorem shift_reaches (hu : u ≤ t) (hn : 2*R ≤ n) (hd : 2*(R-t)+2*u-5 ≤ n-R)
    (X S : Submodule K (V n K)) (hf : AtOrder f t)
    (hx : X ≤ tail n K t) (hs : S ≤ tail n K t)
    (hdx : n-R ≤ finrank K X) (hds : n-R ≤ finrank K S)
    (htie : ∀ i j : Fin n, i.val = t → j.val + 1 = n → Pivot S i → ¬ Pivot S j → ¬ Pivot X j)
    (hsmall : (topMissing S u).card ≤ 1 ∨ u ≤ 2) :
    ∃ g ∈ X, Reaches S f g u := by
  have ht : t ≤ n := by obtain ⟨i,rfl,_⟩ := hf.2; omega
  have := topMissing_rank ht hx
  exact shift_reaches_extended (R:=R) (by omega) (by omega) hd X S hf hx hs hdx hds htie hsmall

end TongWorld.ArithmeticCuts.Pencil
