import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # A coprime quadratic and cubic grid for the seven-element cycle -/

namespace TongWorld.ArithmeticCuts

/-- Reducing the cubic modulo T+1 leaves −(2c+4), which divides T.
The Bézout identity below also works before squaring the linear factor. -/
private theorem scale_coprime {c T D : ℕ} (ht : 2*c+4 ∣ T)
    (hD : (D:ℤ) = (T:ℤ)^3 - ((c:ℤ)+1)*T^2 + ((c:ℤ)+1)*T - 1) :
    Nat.Coprime ((T+1)^2) D := by
  apply Nat.Coprime.pow_left
  apply Nat.isCoprime_iff_coprime.mp
  obtain ⟨v,hv⟩ := ht
  have hv' : (T:ℤ) = (2*(c:ℤ)+4)*v := by exact_mod_cast hv
  refine ⟨1-(v:ℤ)*((T:ℤ)^2-((c:ℤ)+2)*T+2*c+3), v, ?_⟩
  push_cast
  linear_combination (v:ℤ)*hD + hv'

/-- The product grid lies between t⁵ and a fixed multiple of t⁵. -/
theorem seven_scale {c m d₀ t : ℕ} (hc : 3 ≤ c) (hm : 2 ≤ m)
    (hd : 0 < d₀) (ht : 1 ≤ t) :
    let K := (2*c+4)*(m*d₀)
    let T := K*t
    let d₂ := (T+1)^2
    ∃ d₃ : ℕ, (d₃:ℤ) = (T:ℤ)^3 - ((c:ℤ)+1)*T^2 + ((c:ℤ)+1)*T - 1 ∧
      Nat.Coprime d₂ d₃ ∧ t^5 ≤ d₀*d₂*d₃ ∧ d₀*d₂*d₃ ≤ d₀*(K+1)^5*t^5 := by
  intro K T d₂
  have hK : 2*c+4 ≤ K := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hd)
  have hT : 2*c+4 ≤ T := hK.trans (Nat.le_mul_of_pos_right _ ht)
  have hT' : 10*t ≤ T := Nat.mul_le_mul_right t (show 10 ≤ K by omega)
  have htc : t ≤ T-c := by omega
  have ht₁ : t ≤ T-1 := by omega
  have ht₂ : t ≤ T := by omega
  let d₃ := (T-1)*((T-c)*T+1)
  have h3 : (d₃:ℤ) = (T:ℤ)^3 - ((c:ℤ)+1)*T^2 + ((c:ℤ)+1)*T - 1 := by
    unfold d₃
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_add, Nat.cast_mul (T-c) T,
      Nat.cast_sub (by omega : c ≤ T)]
    push_cast
    ring
  refine ⟨d₃,h3,scale_coprime (dvd_mul_of_dvd_left (dvd_mul_right _ _) t) h3,?_,?_⟩
  · have hl : t^2 ≤ d₂ := Nat.pow_le_pow_left (by omega : t ≤ T+1) _
    have hg : t^3 ≤ d₃ := by
      rw [show t^3 = t*(t*t) by ring]
      exact Nat.mul_le_mul ht₁ ((Nat.mul_le_mul htc ht₂).trans (Nat.le_succ _))
    rw [show t^5 = t^2*t^3 by ring]
    exact Nat.mul_le_mul (hl.trans (Nat.le_mul_of_pos_left _ hd)) hg
  · have hg : d₃ ≤ (T+1)^3 := by
      rw [show (T+1)^3 = (T+1)*(T+1)^2 by ring]
      refine Nat.mul_le_mul (by omega : T-1 ≤ T+1) ?_
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.sub_le T c)) 1).trans
        (by nlinarith)
    have hu : T+1 ≤ (K+1)*t := by rw [add_mul,one_mul]; unfold T; omega
    calc
      _ ≤ d₀*d₂*(T+1)^3 := Nat.mul_le_mul_left _ hg
      _ = d₀*(T+1)^5 := by unfold d₂; ring
      _ ≤ d₀*((K+1)*t)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 5)
      _ = _ := by rw [mul_pow,mul_assoc]

end TongWorld.ArithmeticCuts
