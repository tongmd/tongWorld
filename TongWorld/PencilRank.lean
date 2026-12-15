import TongWorld.PencilBridge
import TongWorld.PencilOrder

/-! # A rank bound from the two outer projections of a three-slice matrix -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut Module

variable {n t : ℕ} {K : Type*} [Field K]

private def pad (n : ℕ) : V t K →ₗ[K] V n K where
  toFun x i := if hi : i.val < t then x ⟨i.val, hi⟩ else 0
  map_add' := by
    intro x y
    funext i
    by_cases hi : i.val < t <;> simp [hi]
  map_smul' := by
    intro a x
    funext i
    by_cases hi : i.val < t <;> simp [hi]

private theorem pad_vanish (x : V t K) (i : Fin n) (hi : t ≤ i.val) :
    pad n x i = 0 := dif_neg (not_lt.mpr hi)

private theorem pad_eq_zero (ht : t ≤ n) {x : V t K} (h : pad n x ∈ tail n K t) :
    x = 0 := by
  funext i
  have hi := h (i.castLE ht) i.isLt
  change (if hi : i.val < t then x ⟨i.val, hi⟩ else 0) = 0 at hi
  rw [dif_pos i.isLt] at hi
  exact hi

private def pack (x y z : V n K) (p : Slot n) : K := ![x, y, z] p.1 p.2

omit [Field K] in
private theorem parts_ext {x y : Slot n → K} (h₀ : part x 0 = part y 0)
    (h₁ : part x 1 = part y 1) (h₂ : part x 2 = part y 2) : x = y := by
  funext ⟨a, i⟩
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha with rfl | rfl | rfl
  · exact congrFun h₀ i
  · exact congrFun h₁ i
  · exact congrFun h₂ i

private theorem pack_add (x y z x' y' z' : V n K) :
    pack (x + x') (y + y') (z + z') = pack x y z + pack x' y' z' :=
  parts_ext rfl rfl rfl

private theorem pack_smul (a : K) (x y z : V n K) :
    pack (a • x) (a • y) (a • z) = a • pack x y z :=
  parts_ext rfl rfl rfl

private theorem dot_parts (x y : Slot n → K) :
    x ⬝ᵥ y = part x 0 ⬝ᵥ part y 0 + part x 1 ⬝ᵥ part y 1 + part x 2 ⬝ᵥ part y 2 := by
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

private theorem dot_pad (x : V n K) (hx : x ∈ tail n K t) (w : V t K) :
    x ⬝ᵥ pad n w = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_or_ge i.val t with hi | hi
  · rw [hx i hi, zero_mul]
  · rw [pad_vanish w i hi, mul_zero]

/-- Left lifts with a vanishing initial segment test the third component of
any input whose image lies in the initial segment of the third output. -/
private theorem test_third (ht : t ≤ n) (M : Matrix (Slot n) (Slot n) K)
    (hl : ∀ z : V n K, (∀ i : Fin n, t ≤ i.val → z i = 0) →
      ∃ v : Slot n → K, part v 2 ∈ tail n K t ∧ part (v ᵥ* M) 0 = 0 ∧
        part (v ᵥ* M) 1 = 0 ∧ part (v ᵥ* M) 2 = z)
    {x y : V n K} {z w : V t K}
    (he : M *ᵥ pack x y (pad n z) = -pack 0 0 (pad n w)) :
    z = 0 := by
  apply pad_eq_zero ht
  intro i hi
  obtain ⟨v, hv, h₀, h₁, h₂⟩ := hl (Pi.single i 1)
    (fun j hj => Pi.single_eq_of_ne (by omega) _)
  have hz : v ⬝ᵥ (M *ᵥ pack x y (pad n z)) = 0 := by
    rw [he, dotProduct_neg, dot_parts]
    change -(part v 0 ⬝ᵥ 0 + part v 1 ⬝ᵥ 0 + part v 2 ⬝ᵥ pad n w) = 0
    rw [dotProduct_zero, dotProduct_zero, dot_pad _ hv, zero_add, zero_add, neg_zero]
  rw [dotProduct_mulVec, dot_parts, h₀, h₁, h₂, zero_dotProduct, zero_dotProduct,
    zero_add, zero_add, single_dotProduct, one_mul] at hz
  exact hz

private abbrev Domain (n t : ℕ) (K : Type*) :=
  V (n - t) K × V (n - t) K × V t K × V t K

/-- The first three summands are tested by matrix multiplication. The last
summand is included directly in the third output. -/
private def probe (t : ℕ) (M : Matrix (Slot n) (Slot n) K) :
    Domain n t K →ₗ[K] (Slot n → K) where
  toFun u := M *ᵥ pack (pad n u.1) (pad n u.2.1) (pad n u.2.2.1) + pack 0 0 (pad n u.2.2.2)
  map_add' := by
    rintro ⟨x, y, z, w⟩ ⟨x', y', z', w'⟩
    have he : pack 0 0 (pad n w + pad n w') = pack 0 0 (pad n w) + pack 0 0 (pad n w') :=
      parts_ext (zero_add _).symm (zero_add _).symm rfl
    simp only [Prod.fst_add, Prod.snd_add, map_add, pack_add, he, mulVec_add]
    exact add_add_add_comm _ _ _ _
  map_smul' := by
    rintro a ⟨x, y, z, w⟩
    have he : pack 0 0 (a • pad n w) = a • pack 0 0 (pad n w) :=
      parts_ext (smul_zero a : a • (0 : V n K) = 0).symm
        (smul_zero a : a • (0 : V n K) = 0).symm rfl
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, pack_smul, he, mulVec_smul,
      RingHom.id_apply, smul_add]

/-- Left and right lifts of the first `t` coordinates of the third slot
supply the missing `2t` dimensions beyond the two copies of `P`. -/
theorem block_rank (ht : t ≤ n) (P Q W : Matrix (Fin n) (Fin n) K)
    (hp : LinearMap.ker P.mulVecLin = tail n K (n-t))
    (hl : ∀ z : V n K, (∀ i : Fin n, t ≤ i.val → z i = 0) →
      ∃ v : Slot n → K, part v 2 ∈ tail n K t ∧ part (v ᵥ* block P Q W) 0 = 0 ∧
        part (v ᵥ* block P Q W) 1 = 0 ∧ part (v ᵥ* block P Q W) 2 = z)
    (hr : ∀ z : V n K, (∀ i : Fin n, t ≤ i.val → z i = 0) →
      ∃ v : Slot n → K, part (block P Q W *ᵥ v) 0 = 0 ∧ part (block P Q W *ᵥ v) 1 = 0 ∧
        part (block P Q W *ᵥ v) 2 = z) :
    2*n ≤ (block P Q W).rank := by
  let M := block P Q W
  have hP (x : V (n-t) K) (hx : P *ᵥ pad n x = 0) : x = 0 := by
    apply pad_eq_zero (Nat.sub_le n t)
    rw [← hp, LinearMap.mem_ker, mulVecLin_apply]
    exact hx
  have hinj : Function.Injective (probe t M) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x, y, z, w⟩ he
    change M *ᵥ pack (pad n x) (pad n y) (pad n z) + pack 0 0 (pad n w) = 0 at he
    rw [add_eq_zero_iff_eq_neg] at he
    have hz := test_third ht M hl he
    subst z
    rw [map_zero] at he
    have h₀ := congrArg (fun a => part a 0) he
    have h₁ := congrArg (fun a => part a 1) he
    have h₂ := congrArg (fun a => part a 2) he
    simp only [M, block_mulVec_zero, block_mulVec_one, block_mulVec_two] at h₀ h₁ h₂
    change P *ᵥ pad n y + Q *ᵥ 0 = -(0 : V n K) at h₀
    change -(P *ᵥ pad n x) + W *ᵥ 0 = -(0 : V n K) at h₁
    change -(Q *ᵥ pad n x) - W *ᵥ pad n y = -pad n w at h₂
    have hy := hP y (by simpa only [mulVec_zero, add_zero, neg_zero] using h₀)
    have hx := hP x (by simpa only [mulVec_zero, add_zero, neg_zero, neg_eq_zero] using h₁)
    subst x
    subst y
    have hw : w = 0 := by
      apply pad_eq_zero ht
      have hw' : pad n w = 0 := by
        simpa only [map_zero, mulVec_zero, neg_zero, sub_zero, neg_eq_zero] using h₂.symm
      rw [hw']
      exact Submodule.zero_mem _
    subst w
    rfl
  have hrange : LinearMap.range (probe t M) ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨⟨x, y, z, w⟩, rfl⟩
    obtain ⟨v, h₀, h₁, h₂⟩ := hr (pad n w) (pad_vanish w)
    have hv : M *ᵥ v = pack 0 0 (pad n w) := parts_ext h₀ h₁ h₂
    refine ⟨pack (pad n x) (pad n y) (pad n z) + v, ?_⟩
    rw [mulVecLin_apply, mulVec_add, hv]
    rfl
  have hdim : finrank K (Domain n t K) = 2*n := by
    simp only [Domain, V, finrank_prod, finrank_pi, Fintype.card_fin]
    omega
  rw [← hdim, ← LinearMap.finrank_range_of_inj hinj]
  exact Submodule.finrank_mono hrange

end TongWorld.ArithmeticCuts.Pencil
