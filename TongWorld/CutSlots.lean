import TongWorld.CutBudget
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Cyclic allocation of factors

Row i omits the R consecutive factors starting at i. Conversely every
factor is omitted by exactly R rows, indexed by the backwards interval.
-/

namespace TongWorld.ArithmeticCuts

theorem cut_slots {s R m t : ℕ} (hr : 0 < R) (hs : R ≤ s) (ht : 0 < t)
    (b : Fin s → ℕ) (hb : ∀ j, t ≤ b j) (hmod : ∀ j, b j ≡ 1 [MOD m]) :
    let d := ∏ j, b j
    ∃ w : Fin s → ℕ, (∀ i, w i * t^R ≤ d ∧ w i ≤ d ∧ m ∣ d - w i) ∧
      ∀ j, ∃ e : Fin R ↪ Fin s, ∀ i, i ∉ Set.range e → b j ∣ w i := by
  letI : NeZero s := ⟨(hr.trans_le hs).ne'⟩
  let f := Fin.castLEEmb hs
  let F (i : Fin s) := f.trans (Equiv.addLeft i).toEmbedding
  let S (i : Fin s) := Finset.univ.map (F i)
  let w (i : Fin s) := ∏ j ∈ (S i)ᶜ, b j
  have hprod (T : Finset (Fin s)) : (∏ j ∈ T, b j) ≡ 1 [MOD m] := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty]
    | @insert j T hj ih =>
      rw [Finset.prod_insert hj]
      simpa only [one_mul] using (hmod j).mul ih
  refine ⟨w, ?_, ?_⟩
  · intro i
    have hsize : t^R ≤ ∏ j ∈ S i, b j := by
      have h := Finset.prod_le_prod (s := S i) (f := fun _ => t)
        (fun _ _ => Nat.zero_le _) (fun j _ => hb j)
      simpa only [Finset.prod_const, S, Finset.card_map, Finset.card_univ,
        Fintype.card_fin] using h
    have hl : w i * t^R ≤ ∏ j, b j :=
      (Nat.mul_le_mul_left (w i) hsize).trans_eq (Finset.prod_compl_mul_prod (S i) b)
    have hu : w i ≤ ∏ j, b j := (Nat.le_mul_of_pos_right (w i) (pow_pos ht R)).trans hl
    exact ⟨hl,hu,(Nat.modEq_iff_dvd' hu).mp
      ((hprod (S i)ᶜ).trans (hprod Finset.univ).symm)⟩
  · intro j
    refine ⟨f.trans (Equiv.subLeft j).toEmbedding, ?_⟩
    intro i hi
    apply Finset.dvd_prod_of_mem
    apply Finset.mem_compl.mpr
    intro hj
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hj
    change i + f k = j at hk
    exact hi ⟨k, show j - f k = i from sub_eq_iff_eq_add.mpr hk.symm⟩

end TongWorld.ArithmeticCuts
