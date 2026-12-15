import TongWorld.CutIntegral

/-! # Three-coordinate witnesses of grid energy two -/

namespace TongWorld.ArithmeticCuts

private theorem vec_two {α : Type*} (a b c : α) : ![a,b,c] (2 : Fin 3) = c := rfl

/-- A chain, an edge and a signed diagonal entry, or a two-cycle suffice.
In each case a multiple of the correction modulus kills the determinant
without changing the chosen pair of signed residual entries. -/
theorem three_witness {m d : ℕ} (hd : 0 < d)
    (h : (m:ℤ) ∣ (d:ℤ)^2 ∨ (m:ℤ) ∣ (d:ℤ)*((d:ℤ)-1) ∨
      (m:ℤ) ∣ (d:ℤ)*((d:ℤ)+1) ∨ (m:ℤ) ∣ (d:ℤ)^2-1 ∨ (m:ℤ) ∣ (d:ℤ)^2+1) :
    ∃ F K : Matrix (Fin 3) (Fin 3) ℤ, (∑ i, ∑ j, F i j ^ 2) = 2 ∧
      ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K).det = 0 := by
  -- Positivity is used when the integer witness is rescaled to the denominator grid.
  have _ := hd
  rcases h with ⟨t,ht⟩ | ⟨t,ht⟩ | ⟨t,ht⟩ | ⟨t,ht⟩ | ⟨t,ht⟩
  case' inl.intro =>
    refine ⟨!![0,1,0; 0,0,1; 0,0,0], !![0,0,0; 0,0,0; t,0,0], by decide, ?_⟩
  case' inr.inl.intro =>
    refine ⟨!![0,1,0; 0,0,0; 0,0,1],
      !![0,0,0; -((d:ℤ)+1)*t,0,t; -((d:ℤ)+1)*t,0,t], by decide, ?_⟩
  case' inr.inr.inl.intro =>
    refine ⟨!![0,1,0; 0,0,0; 0,0,-1],
      !![0,0,0; -((d:ℤ)-1)*t,0,t; -((d:ℤ)-1)*t,0,t], by decide, ?_⟩
  case' inr.inr.inr.inl.intro =>
    refine ⟨!![0,1,0; 1,0,0; 0,0,0], !![t,0,-t; 0,0,0; t,0,-t], by decide, ?_⟩
  case' inr.inr.inr.inr.intro =>
    refine ⟨!![0,-1,0; 1,0,0; 0,0,0], !![-t,0,t; 0,0,0; -t,0,t], by decide, ?_⟩
  all_goals
    simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.of_apply, show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl,
      Matrix.cons_val_succ]
    simp +decide [vec_two]
    linear_combination (d:ℤ) * ht

end TongWorld.ArithmeticCuts
