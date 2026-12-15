import TongWorld.CutBudget
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# CRT construction of low-rank integral lifts on a cut

For each factor of the modulus, at most R diagonal entries need to be
represented. Lift the two rectangular factors separately, so their product
has rank at most R even when the chosen entries vary with the factor.
-/

namespace TongWorld.ArithmeticCuts

/-- A common low-rank lift for diagonal data with sparse support modulo
each of a family of pairwise coprime moduli. -/
theorem cut_crt {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] {R : ℕ}
    (b : J → ℕ) (hb : ∀ j, 0 < b j)
    (hp : Pairwise (fun i j => Nat.Coprime (b i) (b j))) (c : I → ℕ)
    (hs : ∀ j, ∃ e : Fin R ↪ I, ∀ i, i ∉ Set.range e → b j ∣ c i) :
    ∃ A : Matrix I I ℤ, ((Int.castRingHom ℝ).mapMatrix A).rank ≤ R ∧
      ∀ i k, ((∏ j, b j : ℕ) : ℤ) ∣ (A i k - if i = k then (c i : ℤ) else 0) := by
  classical
  choose e he using hs
  let lift (a : J → ℕ) := Nat.chineseRemainderOfFinset a b Finset.univ
    (fun i _ => (hb i).ne') (hp.set_pairwise _)
  let u (i : I) (r : Fin R) (j : J) := if i = e j r then c i else 0
  let v (r : Fin R) (k : I) (j : J) : ℕ := if k = e j r then 1 else 0
  let U : Matrix I (Fin R) ℤ := Matrix.of fun i r => ((lift (u i r)).val : ℤ)
  let V : Matrix (Fin R) I ℤ := Matrix.of fun r k => ((lift (v r k)).val : ℤ)
  refine ⟨U * V, ?_, ?_⟩
  · change ((U * V).map (Int.castRingHom ℝ)).rank ≤ R
    rw [Matrix.map_mul]
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    simpa using Matrix.rank_le_card_width (U.map (Int.castRingHom ℝ))
  intro i k
  rw [Nat.cast_prod, Matrix.mul_apply]
  have hcp : Pairwise (fun i j => IsCoprime (b i : ℤ) (b j : ℤ)) :=
    fun {_ _} h => (hp h).isCoprime
  refine Fintype.prod_dvd_of_coprime hcp (fun j => ?_)
  have hmul (r : Fin R) : (b j : ℤ) ∣ U i r * V r k - (u i r j : ℤ) * (v r k j : ℤ) := by
    have h := (((lift (u i r)).property j (Finset.mem_univ _)).mul
      ((lift (v r k)).property j (Finset.mem_univ _))).symm.dvd
    rw [Nat.cast_mul, Nat.cast_mul] at h
    exact h
  have hsum := Finset.dvd_sum (s := Finset.univ) (fun r _ => hmul r)
  rw [Finset.sum_sub_distrib] at hsum
  have hdiag : (b j : ℤ) ∣ (∑ r, (u i r j : ℤ) * (v r k j : ℤ)) -
      if i = k then (c i : ℤ) else 0 := by
    by_cases hi : i ∈ Set.range (e j)
    · obtain ⟨r, rfl⟩ := hi
      rw [Finset.sum_eq_single r]
      · by_cases h : k = e j r
        · subst k
          simp [u, v]
        · simp [u, v, h, Ne.symm h]
      · intro q _ hqr
        have hne : e j r ≠ e j q := fun h => hqr ((e j).injective h).symm
        simp [u, hne]
      · simp
    · have hn (r : Fin R) : i ≠ e j r := fun h => hi ⟨r, h.symm⟩
      by_cases hik : i = k
      · subst k
        simpa [u, hn] using (Int.natCast_dvd_natCast.mpr (he j i hi))
      · simp [u, hn, hik]
  simpa only [sub_add_sub_cancel] using dvd_add hsum hdiag

end TongWorld.ArithmeticCuts
