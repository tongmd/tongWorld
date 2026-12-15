import TongWorld.PencilOrder
import TongWorld.PencilAvoid

/-! # One pair of polynomial multipliers for two independent kernels -/

namespace TongWorld.ArithmeticCuts.Pencil
open Module

variable {n R t : ℕ} {K : Type*} [Field K] {f : V n K}

/-- The two contractions realize all multiples of X^(n-t) modulo Y. -/
def Reaches (Y : Submodule K (V n K)) (f g : V n K) (t : ℕ) : Prop :=
  ∀ z ∈ tail n K (n-t), ∃ u, prod f u ∈ Y ∧ z - prod g u ∈ Y

private def sense (a : Dual K (V n K)) : V n K →ₗ[K] Dual K (V n K) where
  toFun g := a.comp (prod g)
  map_add' g h := by
    apply LinearMap.ext
    intro x
    simp
  map_smul' c g := by
    apply LinearMap.ext
    intro x
    simp

private def seesTop (t : ℕ) (a : Dual K (V n K)) : Prop :=
  ∃ z ∈ tail n K (n-t), a z ≠ 0

private theorem sense_bound {a : Dual K (V n K)} (ht : t ≤ n) (h : seesTop t a) :
    finrank K (LinearMap.ker (sense a)) < t := by
  obtain ⟨z,hz,ha⟩ := h
  have ht' : 0 < t := by
    by_contra! h
    exact ha (by rw [show z = 0 from funext fun i => hz i (by omega),map_zero])
  have hsub : LinearMap.ker (sense a) ≤ tail n K (n-t+1) := by
    intro g hg
    by_cases he : g = 0
    · rw [he]
      exact Submodule.zero_mem _
    obtain ⟨j,hj⟩ := some_order he
    by_cases hle : j ≤ n-t
    · have hr : z ∈ LinearMap.range (prod g) := by
        rw [prod_range hj]
        exact tail_anti hle hz
      obtain ⟨x,rfl⟩ := hr
      exact False.elim (ha (LinearMap.congr_fun (LinearMap.mem_ker.mp hg) x))
    exact tail_anti (by omega : n-t+1 ≤ j) hj.1
  refine (Submodule.finrank_mono hsub).trans_lt ?_
  rw [tail_rank _ (by omega)]
  omega

private def bad (f : V n K) (Y : Submodule K (V n K)) (a : Dual K (V n K)) :=
  (Y.comap (prod f)).dualAnnihilator.comap (sense a)

private theorem bad_bound (hf : AtOrder f t) (Y : Submodule K (V n K))
    (hd : n+t ≤ finrank K (Y.comap (prod f)) + R)
    (a : Dual K (V n K)) (ha : seesTop t a) :
    finrank K (bad f Y a) ≤ R-1 := by
  have ht : t ≤ n := by obtain ⟨i,rfl,_⟩ := hf.2; omega
  have hu := Subspace.finrank_add_finrank_dualAnnihilator_eq (Y.comap (prod f))
  rw [show finrank K (V n K) = n by simp [V]] at hu
  have hs := sense_bound ht ha
  unfold bad
  rw [preimage_rank]
  have he := Submodule.finrank_mono
    (inf_le_right : LinearMap.range (sense a) ⊓ (Y.comap (prod f)).dualAnnihilator ≤
      (Y.comap (prod f)).dualAnnihilator)
  omega

private theorem reaches_of_good {Y : Submodule K (V n K)} {g : V n K}
    (h : ∀ a ∈ Y.dualAnnihilator, seesTop t a → g ∉ bad f Y a) :
    Reaches Y f g t := by
  intro z hz
  let D := Y.comap (prod f)
  let S := Y ⊔ D.map (prod g)
  have hmem : z ∈ S := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S z).mp
    intro a ha
    have hv := (Submodule.mem_dualAnnihilator _).mp ha
    by_contra hne
    apply h a ((Submodule.mem_dualAnnihilator _).mpr
      (fun y hy => hv y ((show Y ≤ S from le_sup_left) hy))) ⟨z,hz,hne⟩
    change sense a g ∈ D.dualAnnihilator
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro u hu
    exact hv _ ((show D.map (prod g) ≤ S from le_sup_right) (Submodule.mem_map.mpr ⟨u,hu,rfl⟩))
  obtain ⟨w,hw,v,hv,he⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
  exact ⟨u,hu,by rwa [← he,add_sub_cancel_right]⟩

/-- A single second multiplier in X reaches the top ideal for both
targets. The codimension bound d may be smaller than the rank budget. -/
theorem common_pair [Fintype K] {d : ℕ} (hR : 0 < R)
    (X Y Z : Submodule K (V n K)) (hx : d+R ≤ finrank K X)
    (hy : n ≤ finrank K Y + d) (hz : n ≤ finrank K Z + d) (hf : AtOrder f t)
    (hy' : n+t ≤ finrank K (Y.comap (prod f)) + R)
    (hz' : n+t ≤ finrank K (Z.comap (prod f)) + R) :
    ∃ g ∈ X, Reaches Y f g t ∧ Reaches Z f g t := by
  classical
  letI : Fintype (Dual K (V n K)) := Fintype.ofInjective
    (fun a : Dual K (V n K) => (a : V n K → K)) DFunLike.coe_injective
  have hh (S : Submodule K (V n K)) (hs : n ≤ finrank K S + d) :
      finrank K S.dualAnnihilator ≤ d := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    rw [show finrank K (V n K) = n by simp [V]] at h
    omega
  have hzero : ¬ seesTop (K:=K) (n:=n) t 0 := fun ⟨_,_,h⟩ => h rfl
  obtain ⟨g,hg,h,h'⟩ := avoid_two hR X hx Y.dualAnnihilator Z.dualAnnihilator
    (hh Y hy) (hh Z hz) (bad f Y) (bad f Z) (seesTop t) hzero
    (bad_bound hf Y hy') (bad_bound hf Z hz')
  exact ⟨g,hg,reaches_of_good h,reaches_of_good h'⟩

end TongWorld.ArithmeticCuts.Pencil
