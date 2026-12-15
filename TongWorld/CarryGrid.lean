import TongWorld.TwistedProduct
import TongWorld.TwistedCycle
import TongWorld.CarryTransfer

/-! # Encoding all mixed radix carries at the original denominator -/

namespace TongWorld.ArithmeticCuts

variable {J : Type*} [Fintype J] [DecidableEq J] {m d : ℕ} {ε : ℝ}

omit [Fintype J] in
/-- Compose scalar congruences for an arbitrary set of simultaneous carries.
No multiplicative law on the chosen scalars is required. -/
private theorem carry_factors {K : Type*} [AddCommGroup K]
    (A : K → K → K → ℤ) (z : J → ℤ) (g : J → K)
    (h : ∀ t i j k, A (i+g t) j k ≡ z t * A i j k [ZMOD (m:ℤ)*d])
    (s : Finset J) (i j k : K) :
    A (i+∑ t ∈ s, g t) j k ≡ (∏ t ∈ s, z t) * A i j k [ZMOD (m:ℤ)*d] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht,Finset.prod_insert ht,add_comm (g t),← add_assoc,mul_assoc]
    exact (h t _ _ _).trans (ih.mul_left _)

/-- A carry occurs exactly at a wrap of the low digit. The high product
is translated by the sum of the corresponding coordinate generators. -/
theorem carry_grid (a b : J → ℕ) [∀ j, NeZero (a j)] [∀ j, NeZero (b j)]
    (hm : 2 ≤ m) (h : TranslatedGrid (∀ j, ZMod (b j)) m d ε) :
    MultiFeasible (fun x y : (∀ j, ZMod (a j)) × (∀ j, ZMod (b j)) =>
      (x.1+y.1, x.2+y.2+(fun j => if a j ≤ (x.1 j).val+(y.1 j).val then 1 else 0)))
      m (Fintype.card (∀ j, ZMod (a j))) d ε := by
  obtain ⟨hd,u,v,w,A,G,E,ha,hg,hs,he⟩ := h
  let g (t : J) : ∀ j, ZMod (b j) := Pi.single t 1
  choose z hz using fun t => hs (g t)
  let f (t : J) (x y : ZMod (a t)) := if a t ≤ x.val+y.val then z t else 1
  have hm' : 2 ≤ m*d := hm.trans (Nat.le_mul_of_pos_right _ hd)
  have hT := twisted_product (fun j => ZMod (a j)) f (fun j => twisted_cycle hm' (z j))
  let p (x y : ∀ j, ZMod (a j)) : ∀ j, ZMod (b j) :=
    fun j => if a j ≤ (x j).val+(y j).val then 1 else 0
  refine carry_transfer p ⟨u,v,w,A,G,E,ha,hg,⟨_,hT,?_⟩,he⟩ hd
  intro x y i j k
  let q (t : J) : Prop := a t ≤ (x t).val+(y t).val
  let s := Finset.univ.filter q
  have hsum : (fun t => if a t ≤ (x t).val+(y t).val then (1 : ZMod (b t)) else 0) =
      ∑ t ∈ s, g t := by
    funext t
    simp only [s,g,Finset.sum_filter,Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · by_cases h : a t ≤ (x t).val+(y t).val <;> simp [q,h]
    · intro l _ hl
      by_cases h : q l <;> simp [h,Pi.single_eq_of_ne (Ne.symm hl)]
  have hprod : (∏ t, f t (x t) (y t)) = ∏ t ∈ s, z t := by
    simp only [s,f,q,Finset.prod_filter]
  dsimp only [p]
  rw [hsum,hprod]
  exact carry_factors A z g hz s i j k

end TongWorld.ArithmeticCuts
