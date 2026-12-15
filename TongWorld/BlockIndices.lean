import Mathlib.Data.Fin.Basic

/-! # Index maps for an asymmetric split of a top coefficient -/

namespace TongWorld.ArithmeticCuts

def blockLow {n : ℕ} (R : ℕ) (i j k : Fin n) : ℤ :=
  if i.val < n - (R-R/2) ∧ j.val < n-R/2 ∧ k.val < n-R/2 ∧
      i.val + j.val + k.val = n-1 then 1 else 0

private def reverseIndex {n : ℕ} (R width pad : ℕ) (i : Fin n) : Fin (R+1) :=
  ⟨if i.val < width then min R (width-1-i.val+pad) else R, by split <;> omega⟩

private theorem reverseIndex_spec {n : ℕ} (R width pad : ℕ) (i : Fin n) :
    let v := (reverseIndex R width pad i).val
    (v < R → i.val < width ∧ v + i.val + 1 = width + pad) ∧
    (i.val < width → v + i.val + 1 ≤ width + pad) := by
  simp only [reverseIndex]
  split <;> omega

theorem block_reverse {n R : ℕ} (hr : 0 < R) (hR : R < n) (hsize : 4*n ≤ 5*R+2) :
    ∃ f g h : Fin n → Fin (R+1), ∀ i j k,
      (if (f i).val + (g j).val + (h k).val = R-1 then (1 : ℤ) else 0) =
        blockLow R i j k := by
  let pad := 2*R + R/2 + 1 - 2*n
  have hpad : pad + 2*n = 2*R + R/2 + 1 := by unfold pad; omega
  refine ⟨reverseIndex R (n-(R-R/2)) pad, reverseIndex R (n-R/2) 0,
    reverseIndex R (n-R/2) 0, ?_⟩
  intro i j k
  have hi := reverseIndex_spec R (n-(R-R/2)) pad i
  have hj := reverseIndex_spec R (n-R/2) 0 j
  have hk := reverseIndex_spec R (n-R/2) 0 k
  unfold blockLow
  split_ifs <;> omega

private def forwardIndex {n : ℕ} (R b : ℕ) (i : Fin n) : Fin (R+1) :=
  ⟨if i.val < R-b then i.val else if n-b ≤ i.val then i.val-(n-R) else R,
    by split_ifs <;> omega⟩

private theorem forwardIndex_spec {n R : ℕ} (hR : R < n) (b : ℕ) (hb : b ≤ R) (i : Fin n) :
    let v := (forwardIndex R b i).val
    (i.val < R-b ∧ v = i.val) ∨ (R-b ≤ i.val ∧ i.val < n-b ∧ v = R) ∨
    (n-b ≤ i.val ∧ v + n = i.val + R ∧ R-b ≤ v) := by
  simp only [forwardIndex]
  split_ifs <;> omega

theorem block_forward {n R : ℕ} (hr : 0 < R) (hR : R < n) :
    ∃ f g h : Fin n → Fin (R+1), ∀ i j k,
      (if (f i).val + (g j).val + (h k).val = R-1 ∧
          (R/2 ≤ (f i).val ∨ R-R/2 ≤ (g j).val ∨ R-R/2 ≤ (h k).val)
        then (1 : ℤ) else 0) + blockLow R i j k =
        if i.val + j.val + k.val = n-1 then 1 else 0 := by
  refine ⟨forwardIndex R (R-R/2), forwardIndex R (R/2), forwardIndex R (R/2), ?_⟩
  intro i j k
  have hi := forwardIndex_spec hR (R-R/2) (by omega) i
  have hj := forwardIndex_spec hR (R/2) (by omega) j
  have hk := forwardIndex_spec hR (R/2) (by omega) k
  unfold blockLow
  split_ifs <;> omega

end TongWorld.ArithmeticCuts
