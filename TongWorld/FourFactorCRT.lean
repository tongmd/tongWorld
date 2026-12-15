import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases

/-! # Lifting three integer factors over pairwise coprime moduli -/

namespace TongWorld.ArithmeticCuts

/-- Bézout weights lift each factor independently. The product modulus
may be zero, in which case the required equality is exact. -/
theorem finite_factor_crt {I J : Type*} [Fintype J] [Nonempty J]
    (H : I → I → I → ℤ) (u v w : J → I → ℤ) (q : J → ℕ)
    (hq : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (h : ∀ r i j k, H i j k ≡ u r i * v r j * w r k [ZMOD (q r : ℤ)]) :
    ∃ a b c : I → ℤ, ∀ i j k, (∏ r, (q r : ℤ)) ∣ H i j k - a i*b j*c k := by
  classical
  have hp : Pairwise (fun i j => IsCoprime (q i : ℤ) (q j : ℤ)) :=
    fun {_ _} hne => (hq hne).isCoprime
  obtain ⟨μ,hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime'
    (s := fun i => (q i:ℤ))).mpr hp
  let A (i : J) := μ i * ∏ j ∈ ({i}ᶜ : Finset J), (q j:ℤ)
  have hs : ∑ i, A i = 1 := hμ
  let lift (f : J → I → ℤ) (x : I) := ∑ i, A i * f i x
  have hl (f : J → I → ℤ) (x : I) (r : J) : f r x ≡ lift f x [ZMOD (q r:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have he : lift f x - f r x = ∑ i, A i * (f i x - f r x) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,lift]
    rw [he]
    apply Finset.dvd_sum
    intro i _
    by_cases hi : r = i
    · simp [hi]
    have hd : (q r:ℤ) ∣ ∏ j ∈ ({i}ᶜ : Finset J), (q j:ℤ) :=
      Finset.dvd_prod_of_mem _ (by simp [hi] : r ∈ ({i}ᶜ : Finset J))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  refine ⟨lift u,lift v,lift w,fun i j k => Fintype.prod_dvd_of_coprime hp (fun r => ?_)⟩
  exact ((h r i j k).trans (((hl u i r).mul (hl v j r)).mul (hl w k r))).symm.dvd

/-- A single integer product with four prescribed local factorizations. -/
theorem four_factor_crt {I : Type*} (H : I → I → I → ℤ)
    (u v w : Fin 4 → I → ℤ) (q : Fin 4 → ℕ)
    (hq : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (h : ∀ r i j k, H i j k ≡ u r i * v r j * w r k [ZMOD (q r : ℤ)]) :
    ∃ a b c : I → ℤ, ∀ i j k, (∏ r, (q r : ℤ)) ∣ H i j k - a i*b j*c k :=
  finite_factor_crt H u v w q hq h

/-- An even step eliminates the only possible common factor of
the two outer terms T+1 and 3T+1. -/
theorem four_grid_coprime {m T : ℕ} (hm : m ∣ T) (ht : Even T) :
    let q : Fin 4 → ℕ := ![m,T+1,2*T+1,3*T+1]
    Pairwise (fun i j => Nat.Coprime (q i) (q j)) := by
  have ht₁ : Nat.Coprime T (T+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have ht₂ : Nat.Coprime T (2*T+1) := (Nat.coprime_mul_right_add_right _ _ _).mpr
    (Nat.coprime_one_right _)
  have ht₃ : Nat.Coprime T (3*T+1) := (Nat.coprime_mul_right_add_right _ _ _).mpr
    (Nat.coprime_one_right _)
  have h₁ := Nat.Coprime.of_dvd_left hm ht₁
  have h₂ := Nat.Coprime.of_dvd_left hm ht₂
  have h₃ := Nat.Coprime.of_dvd_left hm ht₃
  have h₁₂ : Nat.Coprime (T+1) (2*T+1) := by
    rw [show 2*T+1 = T+1+T by omega,Nat.coprime_self_add_right]
    exact ht₁.symm
  have h₂₃ : Nat.Coprime (2*T+1) (3*T+1) := by
    rw [show 3*T+1 = 2*T+1+T by omega,Nat.coprime_self_add_right]
    exact ht₂.symm
  have h₁₃ : Nat.Coprime (T+1) (3*T+1) := by
    rw [show 3*T+1 = T+1+2*T by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_mul_iff_right.mpr ⟨ht.add_one.coprime_two_right,ht₁.symm⟩
  intro q i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | assumption
    | exact Nat.Coprime.symm (by assumption)

end TongWorld.ArithmeticCuts
