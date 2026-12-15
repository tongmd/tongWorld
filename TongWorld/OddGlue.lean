import TongWorld.SevenCompanion
import TongWorld.CycleCRT
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Gluing a cubic and a family of quadratic recurrences -/

namespace TongWorld.ArithmeticCuts

private def oddStep (u : ℕ) (F : ℕ → ℤ) : Prop :=
  ∃ r : Fin 2 → ℤ, ∀ k, F (k+2) ≡ ∑ i, r i * F (k+i.val) [ZMOD (u:ℤ)]

private theorem oddStep.mul {u v : ℕ} {F : ℕ → ℤ} (hu : oddStep u F)
    (hv : oddStep v F) (h : Nat.Coprime u v) : oddStep (u*v) F :=
  cycle_crt h F hu hv

private theorem oddStep.product {l : ℕ} {D : Fin l → ℕ} {F : ℕ → ℤ}
    (hp : Pairwise (fun i j => Nat.Coprime (D i) (D j)))
    (hd : ∀ i, oddStep (D i) F) (U : Finset (Fin l)) :
    oddStep (∏ i ∈ U, D i) F := by
  induction U using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨0, fun k => by rw [Int.modEq_iff_dvd, Nat.cast_one]; exact one_dvd _⟩
  | @insert i U hi ih =>
    rw [Finset.prod_insert hi]
    exact (hd i).mul ih (Nat.coprime_prod_right_iff.mpr fun j hj =>
      hp (fun h => hi (h ▸ hj)))

private theorem oddStep.scale {u : ℕ} {F w : ℕ → ℤ} (A B : ℤ) (x : ZMod u)
    (hF : ∀ k, (F k : ZMod u) = x * w k)
    (hw : ∀ k, (w (k+2) : ZMod u) = A*w k + B*w (k+1)) : oddStep u F := by
  refine ⟨fun i => if i = 0 then A else B, fun k => ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff, Fin.sum_univ_two]
  simp only [if_true, one_ne_zero, if_false, Fin.val_zero, Fin.val_one, add_zero,
    Int.cast_add, Int.cast_mul, hF, hw]
  ring

private theorem oddStep.quad {u : ℕ} {F w : ℕ → ℤ} (a : ℤ) (x : ZMod u)
    (hF : ∀ k, (F k : ZMod u) = x * w k)
    (hw : ∀ k, seqQuad a w k = 0) : oddStep u F := by
  apply oddStep.scale (-1) a x hF
  intro k
  have h := congrArg (Int.cast : ℤ → ZMod u) (hw k)
  unfold seqQuad at h
  push_cast at h ⊢
  linear_combination h

/-- At the modulus −P(−T), divide P(X)−P(−T) by X+T. -/
private theorem oddStep.cube {B T : ℕ} {F s : ℕ → ℤ} (c : ℤ) (x : ZMod B)
    (hB : (B:ℤ) = ((T:ℤ)+1)*((T:ℤ)^2+c*T+1))
    (hF : ∀ k, (F k : ZMod B) = x * ((s (k+1)+(T:ℤ)*s k : ℤ) : ZMod B))
    (hs : ∀ k, seqCube c s k = 0) : oddStep B F := by
  let w := fun k => s (k+1)+(T:ℤ)*s k
  let A := -((T:ℤ)^2+(c+1)*T+(c+1))
  let L := (T:ℤ)+c+1
  apply oddStep.scale (w := w) A L x hF
  intro k
  have h : w (k+2) - A*w k - L*w (k+1) = (B:ℤ)*s k := by
    have h' := hs k
    unfold seqCube at h'
    dsimp only [w,A,L]
    linear_combination h' - s k * hB
  have h' := congrArg (Int.cast : ℤ → ZMod B) h
  push_cast at h'
  rw [ZMod.natCast_self, zero_mul] at h'
  linear_combination h'

/-- The original modulus retains the distinguished quadratic sequence.
Each extra modulus sees exactly one summand, up to scaling. -/
theorem odd_glue {l n m d₀ T B : ℕ} (D : Fin l → ℕ) (c a : ℤ) (b : Fin l → ℤ)
    (s y : ℕ → ℤ) (v : Fin l → ℕ → ℤ) (hT : m*d₀ ∣ T)
    (hB : (B:ℤ) = ((T:ℤ)+1)*((T:ℤ)^2+c*T+1)) (hc : Nat.Coprime (m*d₀) B)
    (hd : ∀ i, D i ≡ 1 [MOD m*d₀] ∧ Nat.Coprime (D i) B)
    (hp : Pairwise (fun i j => Nat.Coprime (D i) (D j)))
    (hs : ∀ k, seqCube c s k = 0) (hy : ∀ k, seqQuad a y k = 0)
    (hv : ∀ i k, seqQuad (b i) (v i) k = 0)
    (h0 : ∀ k, (↑(m*d₀:ℕ):ℤ) ∣ (d₀:ℤ)*cycleSpike n k - s (k+1) - y k - ∑ i, v i k) :
    let W := ∏ i, D i
    let d := d₀*B*W
    let f := fun k => (W:ℤ)*(s (k+1)+(T:ℤ)*s k) +
      (B:ℤ)*∑ i, (↑(∏ j ∈ Finset.univ.erase i, D j):ℤ)*v i k
    ∃ r : Fin 2 → ℤ, let F := fun k => (d:ℤ)*cycleSpike n k - f k
                    ∀ k, F (k+2) ≡ ∑ i, r i * F (k+i.val) [ZMOD ((m*d:ℕ):ℤ)] := by
  intro W d f
  let A := fun i : Fin l => ∏ j ∈ Finset.univ.erase i, D j
  let F := fun k => (d:ℤ)*cycleSpike n k - f k
  change oddStep (m*d) F
  have hD (i : Fin l) : (D i : ZMod (m*d₀)) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hd i).1
  have hprod (U : Finset (Fin l)) : (↑(∏ i ∈ U, D i) : ZMod (m*d₀)) = 1 := by
    rw [Nat.cast_prod]
    exact Finset.prod_eq_one fun i _ => hD i
  have hW : (W : ZMod (m*d₀)) = 1 := hprod _
  have hA (i : Fin l) : (A i : ZMod (m*d₀)) = 1 := hprod _
  have hT' := (ZMod.natCast_zmod_eq_zero_iff_dvd T (m*d₀)).mpr hT
  have hB' : (B : ZMod (m*d₀)) = 1 := by
    simpa [hT'] using congrArg (Int.cast : ℤ → ZMod (m*d₀)) hB
  have hy' : oddStep (m*d₀) F := by
    refine oddStep.quad a 1 ?_ hy
    intro k
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h0 k)
    change ((↑(d₀*B*W:ℕ)*cycleSpike n k - ((W:ℤ)*(s (k+1)+(T:ℤ)*s k) +
      (B:ℤ)*∑ i, (A i:ℤ)*v i k) : ℤ) : ZMod (m*d₀)) = _
    push_cast at h ⊢
    simp only [hW,hB',hT',hA,one_mul,mul_one,zero_mul,add_zero]
    linear_combination h
  have hs' : oddStep B F := by
    refine oddStep.cube c (-(W:ZMod B)) hB ?_ hs
    intro k
    unfold F d f
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hv' (i : Fin l) : oddStep (D i) F := by
    refine oddStep.quad (b i) (-(B:ZMod (D i))*A i) ?_ (hv i)
    intro k
    have hz : (W : ZMod (D i)) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Finset.dvd_prod_of_mem D (Finset.mem_univ i))
    have hsum : (∑ j, (A j : ZMod (D i))*v j k) = (A i : ZMod (D i))*v i k := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      intro j _ hji
      have hz' : (A j : ZMod (D i)) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr
        (Finset.dvd_prod_of_mem D (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩))
      rw [hz', zero_mul]
    change ((↑(d₀*B*W:ℕ)*cycleSpike n k - ((W:ℤ)*(s (k+1)+(T:ℤ)*s k) +
      (B:ℤ)*∑ j, (A j:ℤ)*v j k) : ℤ) : ZMod (D i)) = _
    push_cast
    rw [hz, hsum]
    ring
  have hcop : Nat.Coprime (m*d₀*B) W := by
    refine Nat.coprime_prod_right_iff.mpr fun i _ => Nat.coprime_mul_iff_left.mpr
      ⟨Nat.Coprime.symm ?_, (hd i).2.symm⟩
    rw [← ZMod.isUnit_iff_coprime,hD]
    exact isUnit_one
  rw [show m*d = (m*d₀*B)*W by simp only [d,Nat.mul_assoc]]
  exact (hy'.mul hs' hc).mul (oddStep.product hp hv' Finset.univ) hcop

end TongWorld.ArithmeticCuts
