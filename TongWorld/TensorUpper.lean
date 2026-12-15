import TongWorld.TensorCRT
import TongWorld.CutSharpUpper
import TongWorld.CutScale

/-! # One CP witness for all cuts of a support tensor

Only the support size enters the construction. A separating cut will be
needed for the converse, but the upper bound does not require one.
-/

noncomputable section
namespace TongWorld.ArithmeticCuts
open scoped Classical

variable {V I : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)] [Fintype I]
    {s R m d t : ℕ} {x ε : ℝ}

theorem tensor_of_support_lift (e : I ↪ Entries A) (hd : 0 < d) (w : I → ℕ)
    (hwd : ∀ i, w i ≤ d) (hw : (∑ i, ((w i:ℝ)/d)^2) ≤ ε^2 * Fintype.card I)
    (B : Entries A → ℤ) (hB : CPBound R (fun y => (B y:ℝ)))
    (hc : ∀ y, ((m*d:ℕ):ℤ) ∣ B y - (onSupport e (fun i => d-w i) y:ℤ)) :
    TensorFeasible (supportTensor e) (CPBound R) m d ε := by
  choose g hg using hc
  let E (y : Entries A) := (onSupport e w y:ℝ) / d
  refine ⟨hd,B,fun y => -g y,fun y => (B y:ℝ)/d,E,?_,fun _ => rfl,?_,?_⟩
  · obtain ⟨a,u,h⟩ := hB
    refine ⟨fun r => a r / d,u,fun y => ?_⟩
    dsimp only at h ⊢
    rw [h y,Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  · intro y
    have h := congrArg (Int.cast : ℤ → ℝ) (hg y)
    have hn : (d:ℝ) ≠ 0 := by positivity
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,Nat.cast_mul] at h
    rw [Int.cast_neg]
    unfold E supportTensor
    by_cases hy : y ∈ Set.range e
    · rw [if_pos hy]
      obtain ⟨i,rfl⟩ := hy
      rw [onSupport_at,Nat.cast_sub (hwd i)] at h
      rw [onSupport_at]
      field_simp
      linarith only [h]
    · simp only [if_neg hy,onSupport,dif_neg hy,Nat.cast_zero] at h ⊢
      field_simp
      linarith only [h]
  · rw [support_energy]
    refine le_trans (le_of_eq ?_) hw
    symm
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro y hy
      have hz : onSupport e w y = 0 := dif_neg hy
      simp [E,hz]
    · intro i
      rw [show E (e i) = (w i:ℝ) / d by simp [E,onSupport_at]]

theorem tensor_factor_witness (e : (Fin s ⊕ Fin R) ↪ Entries A)
    (hr : 0 < R) (hs : 0 < s) (hm : 2 ≤ m)
    (hx : 1 ≤ x) (he : (x^(min R s))^2 * ε^2 * ((s:ℝ)+R) = s)
    (ht : x ≤ (t:ℝ)) (b : Fin s → ℕ) (hb : ∀ j, t ≤ b j)
    (hmod : ∀ j, b j ≡ 1 [MOD m]) (hc : ∀ j, Nat.Coprime m (b j))
    (hp : Pairwise (fun i j => Nat.Coprime (b i) (b j))) :
    TensorFeasible (supportTensor e) (CPBound R) m (∏ j, b j) ε := by
  have ht0 : 0 < t := by exact_mod_cast (lt_of_lt_of_le (by linarith : (0:ℝ) < x) ht)
  let d := ∏ j, b j
  have hd : 0 < d := Finset.prod_pos (fun j _ => ht0.trans_le (hb j))
  obtain ⟨w,hw,hj⟩ := cut_slots (lt_min hr hs) (min_le_right R s) ht0 b hb hmod
  let v : Fin s ⊕ Fin R → ℕ := Sum.elim w (fun _ => 0)
  obtain ⟨hv,hsupp⟩ := cut_slots_diagonal (min_le_left R s) b w hw hj
  let B : Option (Fin s) → ℕ := fun j => j.elim m b
  have hB : ∀ j, 0 < B j := by
    rintro (_|j)
    · exact lt_of_lt_of_le (by decide : 0 < 2) hm
    · exact ht0.trans_le (hb j)
  obtain ⟨U,hU,hdvd⟩ := tensor_crt e B hB (cut_adjoin_modulus b hc hp) (fun i => d - v i) hsupp
  have hprod : ∏ j, B j = m*d := by rw [Fintype.prod_option]; rfl
  rw [hprod] at hdvd
  exact tensor_of_support_lift e hd v (fun i => (hv i).1)
    (cut_residual_energy hx hd he w (fun i => (hw i).1) ht) U hU hdvd

/-- Common upper bound for an arbitrary indicator with exactly s+R ones. -/
theorem support_cp_upper (e : I ↪ Entries A) (hcard : Fintype.card I = s + R)
    (hs : 0 < s) (hr : 0 < R) (hm : 2 ≤ m)
    (he : 0 < ε) (hx : 1 ≤ cutScale s R ε) :
    ∃ d, TensorFeasible (supportTensor e) (CPBound R) m d ε ∧ Nat.Coprime d m ∧
      (d:ℝ) ≤ (cutScale s R ε + factorSpacing s m)^s := by
  let f : Fin s ⊕ Fin R ≃ I := Fintype.equivOfCardEq (by simp [hcard])
  let g := f.toEmbedding.trans e
  have heq : supportTensor g = supportTensor e := by
    have hrange : Set.range g = Set.range e := by
      exact f.surjective.range_comp e
    funext y
    simp only [supportTensor,hrange]
    split_ifs <;> rfl
  let x := cutScale s R ε
  let t := ⌈x⌉₊
  have ht : x ≤ (t:ℝ) := Nat.le_ceil x
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have ht0 : 0 < t := Nat.ceil_pos.mpr hx'
  obtain ⟨b,hb,hp⟩ := cut_factors_add s m t hm ht0
  rw [← heq]
  refine ⟨_,tensor_factor_witness g hr hs hm hx (cutScale_spec hs hr he) ht b
      (fun i => (hb i).1) (fun i => (hb i).2.2.2.1) (fun i => (hb i).2.2.2.2) hp,
    Nat.coprime_fintype_prod_left_iff.mpr (fun i => (hb i).2.2.2.2.symm),?_⟩
  rw [Nat.cast_prod]
  have hle (i : Fin s) : (b i:ℝ) ≤ x + factorSpacing s m := by
    have hi := Nat.cast_le (α := ℝ) |>.mpr (hb i).2.1
    have ht1 : (t:ℝ) < x+1 := Nat.ceil_lt_add_one hx'.le
    unfold factorSpacing
    push_cast at hi ⊢
    linarith only [hi,ht1]
  calc
    _ ≤ ∏ _ : Fin s, (x + (factorSpacing s m:ℝ)) :=
      Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hle i)
    _ = _ := by simp [x]

end TongWorld.ArithmeticCuts
end
