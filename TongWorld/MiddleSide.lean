import TongWorld.PencilWitness

/-! # Two endpoints of a family of row and column witnesses -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut

variable {n t u : ℕ} {K : Type*} [Field K] {A B : Table n K} {f g h z : V n K}

def testBlock [NeZero n] (B : Table n K) (f g : V n K) :=
  block (slice B f) (slice B g) (slice B (Pi.single 0 1))

/-- Only the middle slot changes when we change the multiplier. -/
def liftSlots (f g z v : V n K) (i : Slot n) : K :=
  ![v, z - prod g v, prod f v] i.1 i.2

private theorem slot_cancel (hf : AtOrder f t) (hz : z ∈ tail n K (n-t)) (g u : V n K) :
    reverse (prod f (z - prod g u)) + reverse (prod g (prod f u)) = 0 := by
  have he : prod f z = 0 := LinearMap.mem_ker.mp (by rwa [prod_kernel hf])
  rw [← reverse_add,map_sub,he,prod_swap f,sub_add_cancel]
  rfl

def lastIndex (hu : u ≤ n) (i : Fin u) : Slot n := (2,Fin.castLE hu i)

def pulse (K : Type*) [Field K] (hu : u ≤ n) (i : Fin u) : V n K :=
  Pi.single (Fin.castLE hu i) 1

theorem topPulse (hu : u ≤ n) (i : Fin u) : reverse (pulse K hu i) ∈ tail n K (n-u) := by
  intro j hj
  have h : j.rev ≠ Fin.castLE hu i := by
    intro e
    have he := congrArg Fin.val e
    change j.rev.val = i.val at he
    rw [Fin.val_rev] at he
    omega
  exact Pi.single_eq_of_ne h _

variable [NeZero n]

def RowsReady (x : Slot n → K) : Prop := part x 0 = 0 ∧ part x 1 = 0

theorem left_ready (hs : Splits A B) (hf : f ∈ null A) (hg : g ∈ null A)
    (ht : AtOrder f t) (hz : z ∈ tail n K (n-t)) {v : V n K}
    (hv : prod f v ∈ null (turn A)) :
    RowsReady (liftSlots f g z v ᵥ* testBlock B f g) := by
  unfold RowsReady testBlock
  rw [vecMul_block_zero,vecMul_block_one,mul_left hs hf,mul_left hs hg]
  change -reverse (prod f (z - prod g v)) - reverse (prod g (prod f v)) = 0 ∧
    v ᵥ* slice B f - prod f v ᵥ* slice B (Pi.single 0 1) = 0
  rw [sub_eq_add_neg,← neg_add,slot_cancel ht hz,neg_zero,mul_left hs hf,unit_left hs hv,sub_self]
  exact ⟨rfl,rfl⟩

theorem right_ready (hs : Splits A B) (hf : f ∈ null A) (hg : g ∈ null A)
    (ht : AtOrder f t) (hz : z ∈ tail n K (n-t)) {v : V n K}
    (hv : prod f v ∈ null (turn (turn A))) :
    RowsReady (testBlock B f g *ᵥ liftSlots f g z v) := by
  unfold RowsReady testBlock
  rw [block_mulVec_zero,block_mulVec_one,mul_right hs hf,mul_right hs hg]
  change reverse (prod f (z - prod g v)) + reverse (prod g (prod f v)) = 0 ∧
    -(slice B f *ᵥ v) + slice B (Pi.single 0 1) *ᵥ prod f v = 0
  rw [slot_cancel ht hz,mul_right hs hf,unit_right hs hv,neg_add_cancel]
  exact ⟨rfl,rfl⟩

theorem left_end (hs : Splits A B) (hg : g ∈ null A) {v : V n K}
    (hv : reverse z - prod g v ∈ null (turn A)) :
    part (liftSlots f g (reverse z) v ᵥ* testBlock B f g) 2 = z := by
  unfold testBlock
  rw [vecMul_block_two]
  change v ᵥ* slice B g + (reverse z - prod g v) ᵥ* slice B (Pi.single 0 1) = z
  rw [mul_left hs hg,unit_left hs hv,← reverse_add,add_comm (prod g v),sub_add_cancel,reverse_twice]

theorem right_end (hs : Splits A B) (hg : g ∈ null A) {v : V n K}
    (hv : -reverse z - prod g v ∈ null (turn (turn A))) :
    part (testBlock B f g *ᵥ liftSlots f g (-reverse z) v) 2 = z := by
  unfold testBlock
  rw [block_mulVec_two]
  change -(slice B g *ᵥ v) - slice B (Pi.single 0 1) *ᵥ (-reverse z - prod g v) = z
  rw [mul_right hs hg,unit_right hs hv,sub_eq_add_neg,← neg_add,← reverse_add,
    add_comm (prod g v),sub_add_cancel]
  change - -reverse (reverse z) = z
  rw [reverse_twice,neg_neg]

omit [NeZero n] in
theorem lift_orthogonal {w : V n K} {z' : V n K} (q : V n K)
    (ht : AtOrder f t) (hu : u ≤ t) (hi : u ≤ n) (i : Fin u)
    {x : Slot n → K} (h₁ : RowsReady x) (h₂ : part x 2 = pulse K hi i) :
    x ⬝ᵥ liftSlots f q z' w = 0 := by
  have hv : prod f w ∈ tail n K t := by rw [← prod_range ht]; exact ⟨_,rfl⟩
  have hz : prod f w (Fin.castLE hi i) = 0 := hv _ (by change i.val < t; omega)
  have he : x ⬝ᵥ liftSlots f q z' w =
      part x 0 ⬝ᵥ w + part x 1 ⬝ᵥ (z' - prod q w) + part x 2 ⬝ᵥ prod f w := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three]
    rfl
  rw [he,h₁.1,h₁.2,h₂,zero_dotProduct,zero_dotProduct,zero_add,zero_add,
    pulse,single_dotProduct,one_mul,hz]

/-- Varying the multiplier only changes slot 1 of a witness. The
difference of the two test matrices has zero row and column there. -/
theorem left_quadratic (B : Table n K) (f g h z v : V n K) (y : Slot n) :
    ∑ x, (liftSlots f g z v x - liftSlots f h z v x) *
      (testBlock B f g x y - testBlock B f h x y) = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨a,i⟩ _
  rcases y with ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> simp [testBlock,block,liftSlots]

theorem right_quadratic (B : Table n K) (f g h z v : V n K) (x : Slot n) :
    ∑ y, (testBlock B f g x y - testBlock B f h x y) *
      (liftSlots f g z v y - liftSlots f h z v y) = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨a,i⟩ _
  rcases x with ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> simp [testBlock,block,liftSlots]

end TongWorld.ArithmeticCuts.Pencil
