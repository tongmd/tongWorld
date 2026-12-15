import TongWorld.CycleSequence

/-! # Gluing three local recurrences on the seven-element cycle -/

namespace TongWorld.ArithmeticCuts

private def hasTwoStep (n : ℕ) (F : ℕ → ℤ) : Prop :=
  ∃ A B : ZMod n, ∀ k, (F (k+2) : ZMod n) = A*F k + B*F (k+1)

private theorem hasTwoStep.mul {n m : ℕ} {F : ℕ → ℤ} (hn : hasTwoStep n F)
    (hm : hasTwoStep m F) (h : Nat.Coprime n m) : hasTwoStep (n*m) F := by
  obtain ⟨a,b,h₁⟩ := hn
  obtain ⟨c,d,h₂⟩ := hm
  let e := ZMod.chineseRemainder h
  obtain ⟨A,hA⟩ := e.surjective (a,c)
  obtain ⟨B,hB⟩ := e.surjective (b,d)
  refine ⟨A,B,fun k => e.injective ?_⟩
  rw [map_add,map_mul,map_mul,hA,hB,map_intCast,map_intCast,map_intCast]
  exact Prod.ext (h₁ k) (h₂ k)

private theorem hasTwoStep.coeffs {n : ℕ} {F : ℕ → ℤ} (h : hasTwoStep n F) :
    ∃ r : Fin 2 → ℤ, ∀ k, F (k+2) ≡ ∑ i, r i * F (k+i.val) [ZMOD (n:ℤ)] := by
  obtain ⟨A,B,hAB⟩ := h
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective A
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective B
  refine ⟨fun i => if i = 0 then a else b, fun k => ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff, Fin.sum_univ_two]
  simpa only [if_true, one_ne_zero, if_false, Fin.val_zero, Fin.val_one, add_zero,
    Int.cast_add, Int.cast_mul, ha, hb] using hAB k

/-- Modulo P(T), applying T−S to a solution of P(S)s=0 leaves a
solution for the quadratic divided difference of P. -/
private theorem cubic_step (c T D : ℤ) (s : ℕ → ℤ)
    (hD : D = T^3 - (c+1)*T^2 + (c+1)*T - 1)
    (hs : ∀ k, s (k+3) - (c+1)*s (k+2) + (c+1)*s (k+1) - s k = 0) (k : ℕ) :
    let w := fun j => T*s j - s (j+1)
    w (k+2) + (T-(c+1))*w (k+1) + (T^2-(c+1)*T+(c+1))*w k = D*s k := by
  dsimp only
  linear_combination -hs k - s k * hD

/-- At u the new numerator has the sign opposite to the original
one. The two extra factors support their own quadratic recurrences. -/
theorem seven_glue {T d₂ d₃ u : ℕ} (a b c : ℤ) (ht : u ∣ T)
    (hcop : Nat.Coprime d₂ d₃)
    (h3 : (d₃:ℤ) = (T:ℤ)^3 - (c+1)*T^2 + (c+1)*T - 1)
    (h2 : d₂ = (T+1)^2) (d₀ : ℕ) (s v : ℕ → ℤ)
    (hs : ∀ k, s (k+3) - (c+1)*s (k+2) + (c+1)*s (k+1) - s k = 0)
    (hv : ∀ k, v (k+2) - b*v (k+1) + v k = 0)
    (h0 : let F₀ := fun k => (d₀:ℤ)*cycleSpike 7 k - s (k+1) - v k
          ∀ k, (u:ℤ) ∣ F₀ (k+2) - a*F₀ (k+1) + F₀ k) :
    ∃ r : Fin 2 → ℤ,
      let F := fun k => (↑(d₀*d₂*d₃:ℕ):ℤ)*cycleSpike 7 k -
        (d₂:ℤ)*((T:ℤ)*s k - s (k+1)) - (d₃:ℤ)*v k
      ∀ k, F (k+2) ≡ ∑ i, r i * F (k+i.val) [ZMOD ((u*d₂*d₃:ℕ):ℤ)] := by
  let F₀ := fun k => (d₀:ℤ)*cycleSpike 7 k - s (k+1) - v k
  let w := fun k => (T:ℤ)*s k - s (k+1)
  let F := fun k => (↑(d₀*d₂*d₃:ℕ):ℤ)*cycleSpike 7 k - (d₂:ℤ)*w k - (d₃:ℤ)*v k
  have hT := (ZMod.natCast_zmod_eq_zero_iff_dvd T u).mpr ht
  have hu₂ : (d₂:ZMod u) = 1 := by simp only [h2,Nat.cast_pow,Nat.cast_add,Nat.cast_one,hT,
    zero_add, one_pow]
  have hu₃ : (d₃:ZMod u) = -1 := by
    have h := congrArg (Int.cast : ℤ → ZMod u) h3
    simpa [hT] using h
  have hc₂ : Nat.Coprime u d₂ := by
    apply Nat.Coprime.symm
    rw [← ZMod.isUnit_iff_coprime,hu₂]
    exact isUnit_one
  have hc₃ : Nat.Coprime u d₃ := by
    apply Nat.Coprime.symm
    rw [← ZMod.isUnit_iff_coprime,hu₃]
    exact isUnit_one.neg
  have r₀ : hasTwoStep u F := by
    have hF (k : ℕ) : (F k : ZMod u) = -(F₀ k : ZMod u) := by
      unfold F F₀ w
      push_cast
      rw [hu₂,hu₃,hT]
      ring
    refine ⟨-1,a,fun k => ?_⟩
    have hk : (↑(F₀ (k+2) - a*F₀ (k+1) + F₀ k) : ZMod u) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h0 k)
    push_cast at hk
    rw [hF,hF,hF]
    linear_combination -hk
  have r₂ : hasTwoStep d₂ F := by
    have hF (k : ℕ) : (F k : ZMod d₂) = -(d₃:ZMod d₂)*v k := by
      unfold F
      push_cast
      simp
    refine ⟨-1,b,fun k => ?_⟩
    have hk := congrArg (Int.cast : ℤ → ZMod d₂) (hv k)
    push_cast at hk
    rw [hF,hF,hF]
    linear_combination -(d₃:ZMod d₂)*hk
  have r₃ : hasTwoStep d₃ F := by
    have hF (k : ℕ) : (F k : ZMod d₃) = -(d₂:ZMod d₃)*w k := by
      unfold F
      push_cast
      simp
    refine ⟨-((T:ZMod d₃)^2-(c+1)*T+(c+1)),-((T:ZMod d₃)-(c+1)),fun k => ?_⟩
    have hk : ((w (k+2) + ((T:ℤ)-(c+1))*w (k+1) +
        ((T:ℤ)^2-(c+1)*T+(c+1))*w k : ℤ) : ZMod d₃) = ((d₃:ℤ)*s k : ℤ) :=
      congrArg (Int.cast : ℤ → ZMod d₃) (cubic_step c T d₃ s h3 hs k)
    push_cast at hk
    rw [ZMod.natCast_self,zero_mul] at hk
    rw [hF,hF,hF]
    linear_combination -(d₂:ZMod d₃)*hk
  exact ((r₀.mul r₂ hc₂).mul r₃ (Nat.coprime_mul_iff_left.mpr ⟨hc₃,hcop⟩)).coeffs

end TongWorld.ArithmeticCuts
