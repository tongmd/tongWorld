import TongWorld.CutIntegral

/-! # Paired rank-one blocks at a denominator divisible by the modulus -/

namespace TongWorld.ArithmeticCuts
open Matrix

/-- Pair each member of X with its image in Y. The corresponding block
is [[1,d],[1/d,1]], and each unpaired member of Y retains its unit entry.
The factors are exposed so that the same witness can be used for two modes. -/
theorem identity_zero_factors {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m d : ℕ} (p : X ↪ Y) (hd : 0 < d) (hres : m ∣ d) :
    ∃ (A G : Matrix (X ⊕ Y) (X ⊕ Y) ℤ) (L : Matrix (X ⊕ Y) Y ℝ)
      (B : Matrix Y (X ⊕ Y) ℝ) (E : Matrix (X ⊕ Y) (X ⊕ Y) ℝ),
      (∀ i j, (L * B) i j = (A i j : ℝ) / d) ∧
      (∀ i j, (L * B) i j + (m : ℝ) * G i j + E i j =
        (1 : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) i j) ∧
      (∑ i, ∑ j, (E i j)^2) = (Fintype.card X : ℝ) / (d:ℝ)^2 := by
  obtain ⟨k, hk⟩ := hres
  have hk' : (d:ℝ) = m * (k:ℝ) := by exact_mod_cast hk
  have hd' : (d:ℝ) ≠ 0 := by positivity
  let f : X ⊕ Y → Y := Sum.elim p id
  let a : X ⊕ Y → ℤ := Sum.elim (fun _ => d) (fun _ => 1)
  let b : X ⊕ Y → ℤ := Sum.elim (fun _ => 1) (fun _ => d)
  let A : Matrix (X ⊕ Y) (X ⊕ Y) ℤ := Matrix.of fun i j =>
    if f i = f j then a i * b j else 0
  let L : Matrix (X ⊕ Y) Y ℝ := Matrix.of fun i r => if f i = r then (a i : ℝ) else 0
  let B : Matrix Y (X ⊕ Y) ℝ := Matrix.of fun r j => if r = f j then (b j : ℝ) / d else 0
  let G : Matrix (X ⊕ Y) (X ⊕ Y) ℤ := Matrix.of
    (Sum.elim (fun i => Sum.elim (fun _ => 0) (fun j => if p i = j then -(k:ℤ) else 0))
      (fun _ _ => 0))
  let E : Matrix (X ⊕ Y) (X ⊕ Y) ℝ := Matrix.of
    (Sum.elim (fun _ _ => 0)
      (fun i => Sum.elim (fun j => if i = p j then -(d : ℝ)⁻¹ else 0) (fun _ => 0)))
  have ha (i j : X ⊕ Y) : (L * B) i j = (A i j : ℝ) / d := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
    · by_cases he : f i = f j <;> simp [L, B, A, he, mul_div_assoc]
    · intro r _ hr
      simp [L, Ne.symm hr]
    · simp
  refine ⟨A, G, L, B, E, ha, ?_, ?_⟩
  · intro i j
    rw [ha]
    rcases i with i|i <;> rcases j with j|j
    · by_cases h : i = j <;> simp [A, a, b, G, E, f, Matrix.one_apply, h, hd']
    · by_cases h : p i = j
      · simp [A, a, b, G, E, f, Matrix.one_apply, h, hd']
        linarith only [hk']
      · simp [A, a, b, G, E, f, Matrix.one_apply, h]
    · by_cases h : i = p j <;> simp [A, a, b, G, E, f, Matrix.one_apply, h]
    · by_cases h : i = j <;> simp [A, a, b, G, E, f, Matrix.one_apply, h, hd']
  · rw [Finset.sum_comm]
    simp [Fintype.sum_sum_type, E, ite_pow, div_eq_mul_inv]

theorem identity_zero_upper {s R m d : ℕ} {ε : ℝ} (hr : s ≤ R) (hd : 0 < d)
    (hres : m ∣ d) (herr : (s:ℝ) / (d:ℝ)^2 ≤ ε^2 * ↑(s + R : ℕ)) :
    CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R d ε := by
  have hcard : Fintype.card (Fin s ⊕ Fin R) = s + R := by simp
  by_cases h0 : s + R = 0
  · rw [h0]
    refine ⟨hd, 0, 0, 0, 0, by simp, ?_, ?_, by simp⟩ <;> exact fun i => Fin.elim0 i
  letI : Nonempty (Fin s ⊕ Fin R) := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  obtain ⟨A, G, L, B, E, ha, h, he⟩ := identity_zero_factors (Fin.castLEEmb hr) hd hres
  refine (identity_feasible_fin hcard).mp ⟨hd, A, G, L * B, E, ?_, ha, h, ?_⟩
  · exact (rank_mul_le_left L B).trans (L.rank_le_card_width.trans (by simp))
  · rwa [he, identity_energy, hcard, Fintype.card_fin]

end TongWorld.ArithmeticCuts
