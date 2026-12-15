import TongWorld.PencilPair

/-! # Ignoring the initial coefficients in a target subspace -/

namespace TongWorld.ArithmeticCuts.Pencil
open Module

variable {n t : ℕ} {K : Type*} [Field K]

private def projectTail (t : ℕ) : V n K →ₗ[K] V n K where
  toFun x i := if i.val < t then 0 else x i
  map_add' := by
    intro x y
    funext i
    by_cases hi : i.val < t <;> simp [hi]
  map_smul' := by
    intro a x
    funext i
    by_cases hi : i.val < t <;> simp [hi]

private theorem projectTail_eq {x : V n K} (hx : x ∈ tail n K t) :
    projectTail t x = x := by
  funext i
  change (if i.val < t then 0 else x i) = x i
  split
  · exact (hx i ‹_›).symm
  · rfl

private theorem projectTail_range :
    LinearMap.range (projectTail t : V n K →ₗ[K] V n K) = tail n K t := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩ i hi
    exact if_pos hi
  · exact fun x hx => ⟨x, projectTail_eq hx⟩

/-- Test membership in `S` after replacing all coefficients below `t` by zero. -/
def trim (S : Submodule K (V n K)) (t : ℕ) : Submodule K (V n K) :=
  S.comap (projectTail t)

theorem mem_trim {x : V n K} (S : Submodule K (V n K)) (hx : x ∈ tail n K t) :
    x ∈ trim S t ↔ x ∈ S := by
  change projectTail t x ∈ S ↔ x ∈ S
  rw [projectTail_eq hx]

theorem trim_rank (ht : t ≤ n) (S : Submodule K (V n K)) (hs : S ≤ tail n K t) :
    finrank K (trim S t) = finrank K S + t := by
  have h := (projectTail t : V n K →ₗ[K] V n K).finrank_range_add_finrank_ker
  rw [projectTail_range, tail_rank K ht, show finrank K (V n K) = n by simp [V]] at h
  rw [trim, preimage_rank, projectTail_range, inf_eq_right.mpr hs]
  omega

theorem trim_comap {f : V n K} (hf : AtOrder f t) (S : Submodule K (V n K)) :
    (trim S t).comap (prod f) = S.comap (prod f) := by
  apply Submodule.ext
  intro x
  apply mem_trim S
  rw [← prod_range hf]
  exact ⟨x, rfl⟩

theorem reaches_trim {f g : V n K} {S : Submodule K (V n K)}
    (ht : 2*t ≤ n) (hf : AtOrder f t) (hg : g ∈ tail n K t)
    (h : Reaches (trim S t) f g t) : Reaches S f g t := by
  intro z hz
  obtain ⟨u, hu, hv⟩ := h z hz
  have hgu : prod g u ∈ tail n K t := by
    have hu₀ : u ∈ tail n K 0 := fun i hi => (Nat.not_lt_zero _ hi).elim
    simpa only [Nat.add_zero] using prod_tail hg hu₀
  refine ⟨u, ?_, (mem_trim S ((tail n K t).sub_mem (tail_anti (by omega) hz) hgu)).mp hv⟩
  change u ∈ (trim S t).comap (prod f) at hu
  rw [trim_comap hf] at hu
  exact hu

end TongWorld.ArithmeticCuts.Pencil
