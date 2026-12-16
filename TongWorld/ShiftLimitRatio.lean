import TongWorld.ShiftLimitRows

/-! # The ratio of the two source vectors and the case of a large order -/

namespace TongWorld.ArithmeticCuts.Pencil.ShiftLimit
open Module TriCut Finset

variable {n t l a b : ℕ} {K : Type*} [Field K]
variable {x y f g F G q : V n K}

def Hits (t l j : ℕ) (q x : V n K) : Prop :=
  x ∈ target n t l K ∧ prod q x - mono n K j ∈ target n t l K

theorem Hits.top (hn : n = t+2*l+6) (hl : 7 ≤ l) (hx : Hits t l b q x)
    (ha : a < n) (ha' : n ≤ a+4) :
    atN (prod q x) a = if a=b then 1 else 0 := by
  have he := top_target hl hn hx.2 ha'
  rw [atN_sub,atN_mono K ha] at he
  exact sub_eq_zero.mp he

theorem Hits.out (hn : n = t+2*l+6) (hx : Hits t l b q x)
    (hb : n ≤ b+2) : prod q x ∈ row n t l K := by
  have hm : mono n K b ∈ row n t l K := by
    intro i hi
    exact if_neg (by omega)
  exact sub_add_cancel (prod q x) (mono n K b) ▸
    (ShiftLimit.row n t l K).add_mem (target_row hx.2) hm

theorem sparse_of_strip (hn : n = t+2*l+6)
    (hx : prod (mono n K t) x ∈ source n t l K) : sparse l x := by
  intro i hi hi'
  let j : Fin n := ⟨t+i.val,by omega⟩
  rw [←coeff_mono (a:=t) x i j rfl]
  apply hx
  dsimp [j]
  omega

theorem source_tail : source n t l K ≤ tail n K t := by
  intro z hz i hi
  exact hz i (by omega)

/-- Write f = X^t F, solve g = f r, and remove the constant term of r.
The resulting q and F satisfy the same gap constraints on F and Fq. -/
theorem ratio (hn : n = t+2*l+6) (hf : f ∈ source n t l K) (hg : g ∈ source n t l K)
    (ho : AtOrder f t) (hr : Reaches (target n t l K) f g 2) :
    ∃ F q : V n K, AtOrder F 0 ∧ sparse l F ∧ sparse l (prod F q) ∧
      q ∈ tail n K 1 ∧ ∀ j, n ≤ j+2 → j < n → ∃ x, Hits t l j q x := by
  have hmo := mono_order K (by omega : t<n)
  obtain ⟨F,hF⟩ := show f ∈ LinearMap.range (prod (mono n K t)) by
    rw [prod_range hmo]; exact ho.1
  obtain ⟨r,hr'⟩ := show g ∈ LinearMap.range (prod f) by
    rw [prod_range ho]; exact source_tail hg
  let c := atN r 0
  let q := r - c • mono n K 0
  have he : prod f q = g - c • f := by
    unfold q
    rw [map_sub,map_smul,hr',prod_comm f (mono _ _ _),mono_zero]
  refine ⟨F,q,?_,sparse_of_strip hn (hF.symm ▸ hf),sparse_of_strip hn ?_,?_,?_⟩
  · obtain ⟨i,hi,hi'⟩ := ho.2
    let j : Fin n := ⟨0,by omega⟩
    refine ⟨fun u hu => by omega, j, rfl, ?_⟩
    rw [←coeff_mono (a:=t) F j i (by dsimp [j]; omega),hF]
    exact hi'
  · rw [←prod_assoc,hF,he]
    exact (source n t l K).sub_mem hg ((source n t l K).smul_mem c hf)
  · intro i hi
    have hi' : i.val = 0 := by omega
    have hc : c = r i := by rw [←atN_fin r i,hi']
    simp [q,mono,hi',hc]
  · intro j hj hj'
    obtain ⟨u,hu,hu'⟩ := hr (mono n K j) (tail_anti (by omega) (mono_order K hj').1)
    refine ⟨prod f u,hu,?_⟩
    rw [prod_swap,←prod_assoc,he,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
    have hm := (target n t l K).sub_mem ((target n t l K).neg_mem hu')
      ((target n t l K).smul_mem c hu)
    rw [neg_sub,sub_right_comm] at hm
    exact hm

/-- A ratio of order at least l+6 annihilates the whole interval in each
target row. The two surviving coordinates act through a common vector and
its shift by two. Comparing the top two coefficients rules this out. -/
theorem high_fails (hn : n = t+2*l+6) (hl : 7 ≤ l)
    (hq : q ∈ tail n K (l+6)) (hx : Hits t l (n-1) q x) (hy : Hits t l (n-2) q y) :
    False := by
  have hred (z : V n K) (hz : z ∈ target n t l K) :
      prod q z = prod (low t z) (prod q (mono n K (t+1))) := by
    have h := kill (by omega) hq (low_tail hn (target_row hz))
    rw [map_sub,prod_comm (mono _ _ _),prod_swap q,sub_eq_zero] at h
    exact h
  have he : prod (low t x) (prod q y) = prod (low t y) (prod q x) := by
    rw [hred _ hy.1,hred _ hx.1,prod_swap]
  have h1 : atN x (t+1) = 0 := by
    have h := congrArg (fun z => atN z (n-2)) he
    dsimp only at h
    rw [low_apply _ _ (by omega) (by omega),low_apply _ _ (by omega) (by omega),
      hy.top hn hl (by omega) (by omega),hy.top hn hl (by omega) (by omega),
      hx.top hn hl (by omega) (by omega),hx.top hn hl (by omega) (by omega)] at h
    rw [if_pos rfl,if_neg (by omega),if_neg (by omega),if_neg (by omega)] at h
    simpa using h
  have h2 : atN y (t+1) = 0 := by
    have h := congrArg (fun z => atN z (n-1)) he
    dsimp only at h
    rw [low_apply _ _ (by omega) (by omega),low_apply _ _ (by omega) (by omega),
      hy.top hn hl (by omega) (by omega),hy.top hn hl (by omega) (by omega),
      hx.top hn hl (by omega) (by omega),hx.top hn hl (by omega) (by omega)] at h
    rw [if_neg (by omega),if_neg (by omega),if_pos rfl,if_neg (by omega)] at h
    simpa using h.symm
  have he' : atN x (t+3) • prod q y = atN y (t+3) • prod q x := by
    rw [hred _ hy.1,hred _ hx.1]
    simp [low,h1,h2,smul_smul,mul_comm]
  have h3 : atN x (t+3) = 0 := by
    have h := congrArg (fun z => atN z (n-2)) he'
    dsimp only at h
    rw [atN_smul,atN_smul,hy.top hn hl (by omega) (by omega),
      hx.top hn hl (by omega) (by omega),if_pos rfl,if_neg (by omega)] at h
    simpa using h
  have h := hx.top (a:=n-1) hn hl (by omega) (by omega)
  rw [hred _ hx.1] at h
  simp [low,h1,h3] at h

end TongWorld.ArithmeticCuts.Pencil.ShiftLimit
