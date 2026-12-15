import TongWorld.PencilProduct

/-! # Orders and ideals in the truncated polynomial ring -/

namespace TongWorld.ArithmeticCuts.Pencil
open Module

/-- Vectors whose coefficients of degrees below `t` vanish. -/
def tail (n : ℕ) (K : Type*) [Field K] (t : ℕ) : Submodule K (V n K) where
  carrier := {x | ∀ i : Fin n, i.val < t → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    simp only [Pi.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    simp only [Pi.smul_apply, smul_eq_mul, hx i hi, mul_zero]

variable {n t : ℕ} {K : Type*} [Field K] {x f : V n K}

theorem mem_tail : x ∈ tail n K t ↔ ∀ i : Fin n, i.val < t → x i = 0 := Iff.rfl

theorem tail_anti {s : ℕ} (h : s ≤ t) : tail n K t ≤ tail n K s :=
  fun _ hx i hi => hx i (hi.trans_le h)

theorem tail_rank (K : Type*) [Field K] (ht : t ≤ n) :
    finrank K (tail n K t) = n - t := by
  let L : V n K →ₗ[K] V t K :=
    { toFun := fun x i => x (i.castLE ht)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hker : LinearMap.ker L = tail n K t := by
    apply Submodule.ext
    intro y
    rw [LinearMap.mem_ker, mem_tail]
    constructor
    · intro h i hi
      exact congrFun h ⟨i.val, hi⟩
    · intro h
      funext i
      exact h (i.castLE ht) i.isLt
  have hsur : Function.Surjective L := by
    intro y
    refine ⟨fun i => if hi : i.val < t then y ⟨i.val, hi⟩ else 0, ?_⟩
    funext i
    change (if hi : i.val < t then y ⟨i.val, hi⟩ else 0) = y i
    exact dif_pos i.isLt
  have hdim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, hker, finrank_top] at hdim
  simp only [V, finrank_pi, Fintype.card_fin] at hdim
  have h : t + finrank K (tail n K t) = n := hdim
  omega

/-- The first nonzero coefficient of `f` occurs in degree `t`. -/
def AtOrder (f : V n K) (t : ℕ) : Prop :=
  f ∈ tail n K t ∧ ∃ i : Fin n, i.val = t ∧ f i ≠ 0

theorem some_order {x : V n K} (hx : x ≠ 0) : ∃ t, AtOrder x t := by
  classical
  have hn : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ Fin.val hn
  refine ⟨i.val, ?_, i, rfl, (Finset.mem_filter.mp hi).2⟩
  intro j hj
  by_contra hne
  exact not_le_of_gt hj (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

theorem prod_tail {s : ℕ} (hf : f ∈ tail n K t) (hx : x ∈ tail n K s) :
    prod f x ∈ tail n K (t + s) := by
  intro k hk
  rw [prod_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split
  · by_cases hi : i.val < t
    · rw [hf i hi, zero_mul]
    · rw [hx j (by omega), mul_zero]
  · rfl

theorem prod_order {s : ℕ} (hf : AtOrder f t) (hx : AtOrder x s) (h : t + s < n) :
    AtOrder (prod f x) (t + s) := by
  refine ⟨prod_tail hf.1 hx.1, ⟨t + s, h⟩, rfl, ?_⟩
  obtain ⟨hf, i, rfl, hi⟩ := hf
  obtain ⟨hx, j, rfl, hj⟩ := hx
  rw [prod_apply]
  simp only [Fin.val_mk]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [if_pos rfl]
      exact mul_ne_zero hi hj
    · intro b _ hb
      rw [if_neg (by omega)]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    · by_cases hlt : a.val < i.val
      · rw [hf a hlt, zero_mul]
      · rw [hx b (by omega), mul_zero]
    · rfl

theorem prod_kernel (hf : AtOrder f t) : LinearMap.ker (prod f) = tail n K (n - t) := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · intro e
    by_cases hx : x = 0
    · rw [hx]
      exact Submodule.zero_mem _
    obtain ⟨s, hs⟩ := some_order hx
    have h : n - t ≤ s := by
      by_contra! hh
      obtain ⟨i, _, hi⟩ := (prod_order hf hs (by omega)).2
      exact hi (congrFun e i)
    exact tail_anti h hs.1
  · intro hx
    funext i
    exact prod_tail hf.1 hx i (by omega)

theorem prod_range (hf : AtOrder f t) : LinearMap.range (prod f) = tail n K t := by
  obtain ⟨i, hi, _⟩ := hf.2
  have ht : t ≤ n := by omega
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ tail n K 0 := fun j hj => (Nat.not_lt_zero _ hj).elim
    simpa only [Nat.add_zero] using prod_tail hf.1 hx
  · have h := (prod f).finrank_range_add_finrank_ker
    rw [prod_kernel hf, tail_rank K (Nat.sub_le _ _)] at h
    simp only [V, finrank_pi, Fintype.card_fin] at h
    rw [tail_rank K ht]
    have hdim : finrank K (LinearMap.range (prod f)) + (n - (n - t)) = n := h
    omega

end TongWorld.ArithmeticCuts.Pencil
