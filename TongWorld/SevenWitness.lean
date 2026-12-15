import TongWorld.ThreeWitness

/-! # Grid energy three at the exceptional residues modulo seven -/

namespace TongWorld.ArithmeticCuts

/-- On the four residues outside 0 and ±1 modulo seven, a signed two-cycle
with one additional diagonal unit has a singular lift. -/
theorem seven_witness {d : ℕ} (hd : 0 < d)
    (hbad : ¬(7 ∣ d ∨ (7:ℤ) ∣ (d:ℤ)-1 ∨ (7:ℤ) ∣ (d:ℤ)+1)) :
    ∃ F K : Matrix (Fin 3) (Fin 3) ℤ, (∑ i, ∑ j, F i j ^ 2) = 3 ∧
      ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((7:ℤ)*d) • K).det = 0 := by
  have hs : (7:ℤ) ∣ (d:ℤ)^2 + d + 1 ∨ (7:ℤ) ∣ (d:ℤ)^2 - d + 1 := by
    have hd' : (d:ℤ) = ((d-1:ℕ):ℤ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hd).symm
    obtain ⟨k,hk⟩ : ∃ k : ℤ, (d:ℤ) = 7*k+2 ∨ (d:ℤ) = 7*k+4 ∨
        (d:ℤ) = 7*k+3 ∨ (d:ℤ) = 7*k+5 := ⟨((d-1:ℕ):ℤ) / 7,by omega⟩
    rcases hk with hk|hk|hk|hk
    · exact Or.inl ⟨7*k^2+5*k+1,by rw [hk]; ring⟩
    · exact Or.inl ⟨7*k^2+9*k+3,by rw [hk]; ring⟩
    · exact Or.inr ⟨7*k^2+5*k+1,by rw [hk]; ring⟩
    · exact Or.inr ⟨7*k^2+9*k+3,by rw [hk]; ring⟩
  have htwo (a b c : ℤ) : ![a,b,c] (2 : Fin 3) = c := rfl
  rcases hs with ⟨t,ht⟩ | ⟨t,ht⟩
  case' inl.intro =>
    refine ⟨!![-1,-1,0; 1,0,0; 0,0,0], !![-t,-t,t; 0,0,0; -t,-t,t], by decide, ?_⟩
  case' inr.intro =>
    refine ⟨!![1,-1,0; 1,0,0; 0,0,0], !![-t,t,t; 0,0,0; -t,t,t], by decide, ?_⟩
  all_goals
    simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.of_apply, show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl,
      Matrix.cons_val_succ]
    simp +decide [htwo]
    linear_combination (d:ℤ) * ht

end TongWorld.ArithmeticCuts
