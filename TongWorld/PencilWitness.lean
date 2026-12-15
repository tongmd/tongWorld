import TongWorld.PencilSlice
import TongWorld.PencilPair
import TongWorld.PencilSelect

/-! # Row and column witnesses with prescribed last component -/

namespace TongWorld.ArithmeticCuts.Pencil
open Matrix TriCut

variable {n t : ℕ} {K : Type*} [Field K] {f g z : V n K}

private def triple (x y z : V n K) : Slot n → K := fun i => ![x,y,z] i.1 i.2

omit [Field K] in
private theorem part0 (x y z : V n K) : part (triple x y z) 0 = x := rfl
omit [Field K] in
private theorem part1 (x y z : V n K) : part (triple x y z) 1 = y := rfl
omit [Field K] in
private theorem part2 (x y z : V n K) : part (triple x y z) 2 = z := rfl

private theorem cancel (hf : AtOrder f t) (hz : z ∈ tail n K (n-t)) (g u : V n K) :
    reverse (prod f (z - prod g u)) + reverse (prod g (prod f u)) = 0 := by
  have he : prod f z = 0 := LinearMap.mem_ker.mp (by rwa [prod_kernel hf])
  rw [← reverse_add,map_sub,he,prod_swap f,sub_add_cancel]
  rfl

private theorem support (hz : ∀ i : Fin n, t ≤ i.val → z i = 0) :
    reverse z ∈ tail n K (n-t) := by
  intro i hi
  exact hz _ (by rw [Fin.val_rev]; omega)

variable [NeZero n] {A B : Table n K}

theorem left_witness (h : Splits A B) (hf : f ∈ null A) (hg : g ∈ null A)
    (ht : AtOrder f t) (hr : Reaches (null (turn A)) f g t)
    (z : V n K) (hz : ∀ i : Fin n, t ≤ i.val → z i = 0) :
    let M := block (slice B f) (slice B g) (slice B (Pi.single 0 1))
    ∃ v : Slot n → K, part v 2 ∈ tail n K t ∧ part (v ᵥ* M) 0 = 0 ∧
      part (v ᵥ* M) 1 = 0 ∧ part (v ᵥ* M) 2 = z := by
  obtain ⟨u,hu,hv⟩ := hr _ (support hz)
  refine ⟨triple u (reverse z - prod g u) (prod f u),?_,?_,?_,?_⟩
  · rw [← prod_range ht]
    exact ⟨u,rfl⟩
  · rw [vecMul_block_zero,mul_left h hf,mul_left h hg,sub_eq_add_neg,← neg_add]
    exact neg_eq_zero.mpr (cancel ht (support hz) g u)
  · rw [vecMul_block_one,part0,part2,mul_left h hf,unit_left h hu,sub_self]
  · rw [vecMul_block_two,part0,part1,mul_left h hg,unit_left h hv,← reverse_add,add_comm (prod g u),sub_add_cancel,reverse_twice]

theorem right_witness (h : Splits A B) (hf : f ∈ null A) (hg : g ∈ null A)
    (ht : AtOrder f t) (hr : Reaches (null (turn (turn A))) f g t)
    (z : V n K) (hz : ∀ i : Fin n, t ≤ i.val → z i = 0) :
    let M := block (slice B f) (slice B g) (slice B (Pi.single 0 1))
    ∃ v : Slot n → K, part (M *ᵥ v) 0 = 0 ∧ part (M *ᵥ v) 1 = 0 ∧ part (M *ᵥ v) 2 = z := by
  have hn := (tail n K (n-t)).neg_mem (support hz)
  obtain ⟨u,hu,hv⟩ := hr _ hn
  refine ⟨triple u (-reverse z - prod g u) (prod f u),?_,?_,?_⟩
  · rw [block_mulVec_zero,mul_right h hf,mul_right h hg]
    exact cancel ht hn g u
  · rw [block_mulVec_one,part0,part2,mul_right h hf,unit_right h hu,neg_add_cancel]
  · rw [block_mulVec_two,part0,part1,mul_right h hg,unit_right h hv,sub_eq_add_neg,← neg_add,← reverse_add,add_comm (prod g u),sub_add_cancel]
    change - -reverse (reverse z) = z
    rw [reverse_twice,neg_neg]

end TongWorld.ArithmeticCuts.Pencil
