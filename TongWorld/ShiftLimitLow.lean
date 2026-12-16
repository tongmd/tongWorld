import TongWorld.ShiftLimitRatio

/-! # A short ratio cannot reach both highest positions -/

namespace TongWorld.ArithmeticCuts.Pencil.ShiftLimit
open Module TriCut Finset

variable {n t l a b : ℕ} {K : Type*} [Field K]
variable {x y f g F G q : V n K}

theorem row_order (hx : x ∈ row n t l K) (ho : AtOrder x a) :
    a = t+1 ∨ a = t+3 ∨ t+l ≤ a := by
  obtain ⟨i,rfl,hi⟩ := ho.2
  by_contra h
  exact hi (hx i h)

theorem no_first (hn : n = t+2*l+6) (hl : 7 ≤ l)
    (hq : AtOrder q b) (hb : 1 ≤ b) (hb' : b ≤ 3)
    (hx : x ∈ row n t l K) (hy : prod q x ∈ row n t l K)
    (hz : atN x (t+1) = 0) : x ∈ tail n K (t+l) := by
  by_cases he : x = 0
  · rw [he]; exact Submodule.zero_mem _
  obtain ⟨j,hj⟩ := some_order he
  rcases row_order hx hj with h|h|h
  · obtain ⟨i,hi,hi'⟩ := hj.2
    rw [←h,←hi,atN_fin] at hz
    exact (hi' hz).elim
  · have := row_order hy (prod_order hq hj (by omega))
    omega
  · exact tail_anti h hj.1

theorem first_nonzero (hn : n = t+2*l+6) (hl : 7 ≤ l)
    (hF : sparse l F) (hG : sparse l (prod F q)) (hFo : AtOrder F 0)
    (hq : AtOrder q b) (hb : 1 ≤ b) (hb' : b ≤ 3)
    (hx : Hits t l (n-1) q x) : atN x (t+1) ≠ 0 := by
  intro hz
  have hxh := no_first hn hl hq hb hb' (target_row hx.1) (hx.out hn (by omega)) hz
  have hv : prod q x - mono n K (n-1) ∈ tail n K (t+l) :=
    (tail n K (t+l)).sub_mem (tail_anti (by omega) (prod_tail hq.1 hxh))
      (tail_anti (by omega) (mono_order K (by omega : n-1<n)).1)
  have h := sparse_top hl hn hF hv hx.2
  rw [map_sub,atN_sub,←prod_assoc,sparse_top hl hn hG hxh hx.1,zero_sub,neg_eq_zero,
    prod_comm,atN_shift _ (by omega) le_rfl,Nat.sub_self] at h
  obtain ⟨i,hi,hi'⟩ := hFo.2
  rw [←hi,atN_fin] at h
  exact hi' h

/-- The low relation annihilates a row starting in the long interval. -/
theorem low_cancels (hn : n = t+2*l+6) (hl : 7 ≤ l)
    (hF : sparse l F) (hG : sparse l (prod F q)) (hFo : AtOrder F 0)
    (hx : x ∈ row n t l K) (hv : prod q x ∈ row n t l K)
    (hy : y ∈ tail n K (t+l)) :
    prod (low t x) (prod q y) = prod (low t (prod q x)) y := by
  have hh := syzygy hn hl hF hG hx hv (by rw [prod_assoc])
  have h := kill (by omega) hh hy
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,prod_assoc,prod_assoc,prod_assoc,prod_swap q] at h
  exact (inj_unit hFo h).symm

/-- Use the witness for the last position to cancel the first coefficient
of the witness for the penultimate one. The new row starts in the long
interval, where the low relation forces its penultimate output to vanish. -/
theorem low_fails (hn : n = t+2*l+6) (hl : 7 ≤ l)
    (hF : sparse l F) (hG : sparse l (prod F q)) (hFo : AtOrder F 0)
    (hq : AtOrder q b) (hb : 1 ≤ b) (hb' : b ≤ 3)
    (hx : Hits t l (n-1) q x) (hy : Hits t l (n-2) q y) : False := by
  have hx1 := first_nonzero hn hl hF hG hFo hq hb hb' hx
  let z := atN x (t+1) • y - atN y (t+1) • x
  have hz : z ∈ target n t l K :=
    (target n t l K).sub_mem ((target n t l K).smul_mem _ hy.1)
      ((target n t l K).smul_mem _ hx.1)
  have hv : prod q z ∈ row n t l K := by
    dsimp [z]
    rw [map_sub,map_smul,map_smul]
    exact (row n t l K).sub_mem ((row n t l K).smul_mem _ (hy.out hn (by omega)))
      ((row n t l K).smul_mem _ (hx.out hn (by omega)))
  have hzh := no_first hn hl hq hb hb' (target_row hz) hv (by simp [z,mul_comm])
  have he := low_cancels hn hl hF hG hFo (target_row hx.1) (hx.out hn (by omega)) hzh
  have h := congrArg (fun v => atN v (n-2)) he
  dsimp only at h
  rw [low_apply _ _ (by omega) (by omega),low_apply _ _ (by omega) (by omega),
    top_target hl hn hz (by omega),top_target hl hn hz (by omega)] at h
  unfold z at h
  simp only [map_sub,map_smul,atN_smul,atN_sub] at h
  rw [hy.top hn hl (by omega) (by omega),hx.top hn hl (by omega) (by omega),
    hy.top hn hl (by omega) (by omega),hx.top hn hl (by omega) (by omega),
    if_pos rfl,if_neg (by omega),if_neg (by omega),if_neg (by omega)] at h
  simp [hx1] at h

/-- Arbitrary multipliers from the prescribed source fail for this target
when the first multiplier has the minimum order t. -/
theorem not_reaches (hn : n = t+2*l+6) (hl : 7 ≤ l)
    (hf : f ∈ source n t l K) (hg : g ∈ source n t l K)
    (ho : AtOrder f t) : ¬ Reaches (target n t l K) f g 2 := by
  intro hr
  obtain ⟨F,q,hFo,hF,hG,hq,h⟩ := ratio hn hf hg ho hr
  obtain ⟨x,hx⟩ := h (n-1) (by omega) (by omega)
  obtain ⟨y,hy⟩ := h (n-2) (by omega) (by omega)
  by_cases hq' : q ∈ tail n K (l+6)
  · exact high_fails hn hl hq' hx hy
  have hne : q ≠ 0 := fun he => hq' (he.symm ▸ (tail n K (l+6)).zero_mem)
  obtain ⟨b,hb⟩ := some_order hne
  obtain ⟨i,hi,hi'⟩ := hb.2
  have hb1 : 1 ≤ b := by
    by_contra! h
    exact hi' (hq i (by omega))
  have hb2 : b < l+6 := by
    by_contra! h
    exact hq' (tail_anti h hb.1)
  obtain ⟨j,hj,hj'⟩ := (prod_order hFo hb (by omega)).2
  have hb3 : b ≤ 3 := by
    by_contra! h
    exact hj' (hG j (by omega) (by omega))
  exact low_fails hn hl hF hG hFo hb hb1 hb3 hx hy

end TongWorld.ArithmeticCuts.Pencil.ShiftLimit
