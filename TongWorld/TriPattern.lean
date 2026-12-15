import TongWorld.TriMask
import TongWorld.AxesValue
import TongWorld.TriDetect

/-! # Triangular certificates for square minors at any order -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix
variable {n r : ℕ}

def Sees (s : Fin 3 → Fin n) (m : ℕ × ℕ × ℕ) (x y : Slot n) : Prop :=
  m.1.testBit (pick s x.1 y.1).val = true ∨ m.2.1.testBit x.2.val = true ∨
  m.2.2.testBit y.2.val = true

def Chain {l : ℕ} (m : ℕ × ℕ × ℕ) (s : Fin 3 → Fin n) (d : Arm n l) : Prop :=
  (∀ i, (d i).1.1 ≠ (d i).2.1 ∧ Sees s m (d i).1 (d i).2 ∧
    weight s (d i).1 (d i).2 + 1 = n) ∧
  ∀ i j, i < j → (d i).1.1 = (d j).2.1 ∨
    (Sees s m (d i).1 (d j).2 ∧ n ≤ weight s (d i).1 (d j).2)

def MinorCert (n r : ℕ) (m : ℕ × ℕ × ℕ) : Prop := ∃ (s : Fin 3 → Fin n) (d : Arm n (r+r)), Chain m s d

variable {K : Type*} [Field K] {T : Table n K} {X Y Z : Fin n → Prop}
    {s : Fin 3 → Fin n} {m : ℕ × ℕ × ℕ} {x y : Slot n}

private theorem seen (h : Visible T X Y Z) (hu : Uses m X Y Z) (hv : Sees s m x y) :
    (weight s x y + 1 = n → T (pick s x.1 y.1) x.2 y.2 ≠ 0) ∧
    (n ≤ weight s x y → T (pick s x.1 y.1) x.2 y.2 = 0) :=
  h _ _ _ (hv.imp (hu.1 _) (fun a => a.imp (hu.2.1 _) (hu.2.2 _)))

private theorem certify (h : Visible T X Y Z) (hu : Uses m X Y Z) (hc : MinorCert n r m) :
    ∃ (s : Fin 3 → Fin n) (u v : Arm n r), (test s T u v).det ≠ 0 := by
  obtain ⟨s,d,hdiag,htri⟩ := hc
  let P := panel s T (fun i => (d i).1) (fun i => (d i).2)
  have hp : P.BlockTriangular OrderDual.toDual := by
    intro i j hlt
    change cut s T (d i).1 (d j).2 = 0
    rcases htri i j hlt with he|⟨hs,hw⟩
    · simp [cut,he]
    · have hz := (seen h hu hs).2 hw
      simp [cut,hz]
  have hd : P.det ≠ 0 := by
    rw [det_of_lowerTriangular P hp]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    obtain ⟨he,hs,hw⟩ := hdiag i
    have hn := (seen h hu hs).1 hw
    simp only [P,panel,of_apply,cut,if_neg he]
    split <;> simp [hn]
  let e : Fin r ⊕ Fin r ≃ Fin (r+r) := finSumFinEquiv
  let u := fun i : Fin r => d (e (.inl i))
  let v := fun i : Fin r => (d (e (.inr i))).swap
  refine ⟨s,u,v,?_⟩
  have he : test s T u v = P.submatrix e e := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> rfl
  rwa [he,det_submatrix_equiv_self]

private theorem chain_adapt (A : Table n K) :
    ∃ X : Fin n → Fin n → K, ∀ i, AxesLead (X i) i.val ∧
      (orders A i → ∀ j k, ∑ a, X i a * A a j k = 0) := by
  classical
  suffices h : ∀ i : Fin n, ∃ x : Fin n → K, AxesLead x i.val ∧
      (orders A i → ∀ j k, ∑ a, x a * A a j k = 0) by
    choose X hX using h
    exact ⟨X,hX⟩
  intro i
  by_cases h : orders A i
  · obtain ⟨x,hx,hx'⟩ := h
    exact ⟨x,⟨⟨i,rfl,hx'.1⟩,hx'.2⟩,fun _ j k => congrFun hx (j,k)⟩
  · exact ⟨fun j => if j=i then 1 else 0,⟨⟨i,rfl,by simp⟩,
      fun j hj => if_neg (by omega)⟩,fun hi => (h hi).elim⟩

/-- A verified triangular pattern in kernel coordinates certifies a
minor of the other summand. -/
theorem chain_detect {A B : Table n K} (h : Splits A B) (hm : MinorCert n r m)
    (hu : Uses m (orders A) (orders (turn A)) (orders (turn (turn A)))) : Detected r B := by
  obtain ⟨X,hX⟩ := chain_adapt A
  obtain ⟨Y,hY⟩ := chain_adapt (turn A)
  obtain ⟨Z,hZ⟩ := chain_adapt (turn (turn A))
  have hv : Visible (fun i j k => eval3 B (X i) (Y j) (Z k))
      (orders A) (orders (turn A)) (orders (turn (turn A))) := by
    intro i j k ht
    have hz : axesValue A (X i) (Y j) (Z k) = 0 := by
      rcases ht with hx|hy|hz
      · exact axes_kill_first ((hX i).2 hx)
      · exact axes_kill_second ((hY j).2 hy)
      · exact axes_kill_third ((hZ k).2 hz)
    exact axes_value_lead (B := B) (fun i j k => by rw [h]; exact if_congr (by omega) rfl rfl)
      hz (hX i).1 (hY j).1 (hZ k).1
  exact ⟨X,Y,Z,certify hv hu hm⟩

end TongWorld.ArithmeticCuts.TriCut
