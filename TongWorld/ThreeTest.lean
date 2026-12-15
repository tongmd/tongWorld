import TongWorld.ThreeCorner
import TongWorld.ThreeGrid
import TongWorld.ThreeResidue
import TongWorld.ResidueRank

/-! # Necessary congruences at grid energy two -/

namespace TongWorld.ArithmeticCuts
variable {m d : ℕ}

/-- One of the five quadratic divisibilities must hold.
The modulus can be composite and can share factors with d. -/
def quadraticResidueTest (m d : ℕ) : Prop :=
  (m:ℤ) ∣ (d:ℤ)^2 ∨ (m:ℤ) ∣ (d:ℤ)*((d:ℤ)-1) ∨
  (m:ℤ) ∣ (d:ℤ)*((d:ℤ)+1) ∨ (m:ℤ) ∣ (d:ℤ)^2-1 ∨ (m:ℤ) ∣ (d:ℤ)^2+1

theorem three_necessary (hm : 2 ≤ m) (hd : 0 < d) (F K : Matrix (Fin 3) (Fin 3) ℤ)
    (he : (∑ i, ∑ j, F i j ^ 2) ≤ 2)
    (h : ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K).det = 0) :
    quadraticResidueTest m d := by
  obtain ⟨i,j,hij,hc,hdiv⟩ := three_corner F K hd he h
  by_contra hbad
  apply hbad
  apply three_residue hc _ hdiv
  intro heq hi _ _
  have hj : F j j ≠ 0 := heq ▸ hi
  obtain ⟨hs,hdiag⟩ := three_diagonal F he hij hi hj
  have hnd : ¬ (m:ℤ) ∣ (d:ℤ) - F i i := by
    intro hdv
    apply hbad
    rcases hs with hs|hs
    · exact Or.inr (Or.inl (dvd_mul_of_dvd_right (by rwa [hs] at hdv) _))
    · exact Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right (by simpa [hs] using hdv) _)))
  obtain ⟨Z,hz,hZ⟩ := three_lift hd F K h
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun x y => (F x y:ℝ) / d
  have hcap := residue_rows_rank hm (F i i) hnd K Z E hz hZ Finset.univ (by
    intro x _
    constructor
    · by_cases hx : F x x = 0
      · exact Or.inl (by simp [E,hx])
      have hxx : F x x = F i i := by
        rcases hdiag x x hx with h|h
        · rw [show x = i from congrArg Prod.fst h]
        · rw [show x = j from congrArg Prod.fst h,heq]
      right
      simp only [E,Matrix.of_apply,hxx,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
    · intro y hy
      have hxy : F x y = 0 := by
        by_contra hn
        rcases hdiag x y hn with h|h <;>
          exact hy ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
      simp [E,hxy])
  simp at hcap

end TongWorld.ArithmeticCuts
