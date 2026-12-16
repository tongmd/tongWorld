import TongWorld.WeightDetect

/-! # Triangular minors on three arbitrary sums of retained slices -/

namespace TongWorld.ArithmeticCuts.TriCut
open Finset Matrix

variable {n r d : ℕ} {a b c : Fin n → ℕ} {K : Type*} [Field K]

/-- On each diagonal there is at most one contributing slice, even
when the three contractions use overlapping lists of indices. -/
def retained (a b c : Fin n → ℕ) (d mask : ℕ) (j k : Fin n) : Bool :=
  if h : j.val+k.val < n then
    let i : Fin n := ⟨n-1-(j.val+k.val),by omega⟩
    mask.testBit i.val && a i + b j + c k == d
  else false

def initialEntry (a b c : Fin n → ℕ) (d : ℕ) (s : Fin 3 → ℕ) (x y : Slot n) : Bool :=
  x.1 != y.1 && retained a b c d (s (x.1+y.1)) x.2 y.2

def InitialChain (a b c : Fin n → ℕ) (d : ℕ) (s : Fin 3 → ℕ) (t : Arm n (r+r)) : Prop :=
  (∀ i, initialEntry a b c d s (t i).1 (t i).2 = true) ∧
    ∀ i j, i < j → initialEntry a b c d s (t i).1 (t j).2 = false

private def basisMask (K : Type*) [Field K] (n mask : ℕ) : Fin n → K :=
  fun i => if mask.testBit i.val then 1 else 0

private def axis (K : Type*) [Field K] (j : Fin n) : Fin n → K :=
  fun i => if j=i then 1 else 0

private theorem eval_retained (K : Type*) [Field K] (a b c : Fin n → ℕ) (d mask : ℕ)
    (j k : Fin n) :
    eval3 (initial K a b c d) (basisMask K n mask) (axis K j) (axis K k) =
      if retained a b c d mask j k then 1 else 0 := by
  simp only [eval3,axis,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,
    mem_univ,if_true]
  by_cases h : j.val+k.val < n
  · let i : Fin n := ⟨n-1-(j.val+k.val),by omega⟩
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · have he : i.val+j.val+k.val+1=n := by dsimp [i]; omega
      rw [initial,if_congr (and_iff_left he) rfl rfl]
      rw [retained,dif_pos h]
      change basisMask K n mask i * (if a i+b j+c k = d then 1 else 0) =
        if (mask.testBit i.val && a i+b j+c k == d) then 1 else 0
      by_cases hb : mask.testBit i.val = true <;> by_cases hd : a i+b j+c k=d <;>
        simp [basisMask,hb,hd]
    · intro t _ ht
      have he : t.val+j.val+k.val+1 ≠ n := by
        have hi : i.val=n-1-(j.val+k.val) := rfl
        omega
      simp [initial,he]
  rw [if_neg (by simp [retained,h])]
  exact sum_eq_zero fun i _ => by simp [initial,show i.val+j.val+k.val+1 ≠ n by omega]

theorem detected_initial_chain {s : Fin 3 → ℕ} {t : Arm n (r+r)} (hn : 3 ≤ n)
    (hc : InitialChain a b c d s t) : Detected r (initial K a b c d) := by
  let U : Rows n K := Function.extend (Fin.castLE hn) (fun i => basisMask K n (s i)) 0
  let T : Table n K := fun i j k =>
    eval3 (initial K a b c d) (U i) (axis K j) (axis K k)
  have ne (x y : Slot n) :
      cut (Fin.castLE hn) T x y ≠ 0 ↔ initialEntry a b c d s x y = true := by
    simp only [cut,pick,T,U,(Fin.castLE_injective hn).extend_apply,eval_retained,
      initialEntry,Bool.and_eq_true,bne_iff_ne]
    split_ifs <;> simp_all
  let P := panel (Fin.castLE hn) T (fun i => (t i).1) (fun i => (t i).2)
  have hp : P.BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact not_ne_iff.mp fun h => Bool.false_ne_true ((hc.2 i j hij).symm.trans ((ne _ _).mp h))
  have hd : P.det ≠ 0 := by
    rw [det_of_lowerTriangular P hp]
    exact prod_ne_zero_iff.mpr fun i _ => (ne _ _).mpr (hc.1 i)
  let e : Fin r ⊕ Fin r ≃ Fin (r+r) := finSumFinEquiv
  let u : Arm n r := fun i => t (e (.inl i))
  let v : Arm n r := fun i => (t (e (.inr i))).swap
  refine ⟨U,axis K,axis K,Fin.castLE hn,u,v,?_⟩
  change (test (Fin.castLE hn) T u v).det ≠ 0
  have he : test (Fin.castLE hn) T u v = P.submatrix e e := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> rfl
  rwa [he,det_submatrix_equiv_self]

end TongWorld.ArithmeticCuts.TriCut
