import TongWorld.FiveSequence

/-! # Three products on the cyclic group of order five via a quartic grid -/

namespace TongWorld.ArithmeticCuts

/-- The periodic vector of sum zero used in the affine error numerator. -/
private def quarticS (x : ZMod 5) : ℤ :=
  if x = 0 then 2 else if x = 1 then -2 else if x = 2 then -1 else if x = 3 then 0 else 1

private def quarticF (T d : ℤ) (x : ZMod 5) : ℤ :=
  d*(if x = 0 then 1 else 0) - (T*quarticS x - quarticS (x+1))

/-- For g(X) = 1+X+X²+X³+X⁴ the recurrence polynomial is
(g(X)−g(T))/(X−T) − g(T)(X+1). Its residual is divisible by g(T)(T−1). -/
private theorem quartic_identity (T d : ℤ) (hd : d = T^4+T^3+T^2+T+1) (x : ZMod 5) :
    let F := quarticF T d
    ∃ v : ℤ, F (x+3) + (T+1)*F (x+2) - (T^3+T^4)*F (x+1) - T^4*F x = d*(T-1)*v := by
  intro F
  have hx : ∀ y : ZMod 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  rcases hx x with rfl|rfl|rfl|rfl|rfl
  · refine ⟨-(T^3+T^2+T+1), ?_⟩
    simp +decide [F, quarticF, quarticS, hd]
    ring
  · refine ⟨-3, ?_⟩
    simp +decide [F, quarticF, quarticS, hd]
    ring
  · refine ⟨-1, ?_⟩
    simp +decide [F, quarticF, quarticS, hd]
    ring
  · refine ⟨2, ?_⟩
    simp +decide [F, quarticF, quarticS, hd]
    ring
  · refine ⟨-T^3-2*T^2-2*T+1, ?_⟩
    simp +decide [F, quarticF, quarticS, hd]
    ring

private theorem quartic_size {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) :
    let T := 1 + m*t
    let d := T^4+T^3+T^2+T+1
    t^4 ≤ d ∧ d ≤ 5*(m+1)^4*t^4 := by
  intro T d
  have hlo : t ≤ T := by
    have := Nat.mul_le_mul_right t (by omega : 1 ≤ m)
    unfold T
    omega
  have hhi : T ≤ (m+1)*t := by rw [add_mul,one_mul]; unfold T; omega
  have hT := ht.trans hlo
  have h1 : 1 ≤ T^4 := one_le_pow₀ hT
  have h2 : T^2 ≤ T^4 := Nat.pow_le_pow_right hT (by decide)
  have h3 : T^3 ≤ T^4 := Nat.pow_le_pow_right hT (by decide)
  have h4 : T ≤ T^4 := by simpa using Nat.pow_le_pow_right hT (by decide : 1 ≤ 4)
  constructor
  · exact (Nat.pow_le_pow_left hlo 4).trans (by unfold d; omega)
  · rw [mul_assoc,← mul_pow]
    exact (show d ≤ 5*T^4 by unfold d; omega).trans
      (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hhi _))

/-- The five-label addition table has a rank-three lift with denominator
O(t⁴) and relative error O(t⁻³) at every fixed modulus. -/
theorem five_quartic {m : ℕ} (hm : 2 ≤ m) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^4 ∧
      MultiFeasible (fun i j : ZMod 5 => i+j) m 3 d (B/(t:ℝ)^3) := by
  let s := fun k : ℕ => (m:ℤ) * quarticS k
  let w := fun k : ℕ => quarticS k - quarticS ((k:ZMod 5)+1)
  refine ⟨5*(m+1)^4, five_growth hm (by decide : 0 < 3) 3 1 s w _ ?_⟩
  intro t ht
  let T := 1+m*t
  let d := T^4+T^3+T^2+T+1
  let c := fun i : Fin 3 =>
    if i = 0 then (T:ℤ)^4 else if i = 1 then (T:ℤ)^3+(T:ℤ)^4 else -((T:ℤ)+1)
  obtain ⟨hl,hu⟩ := quartic_size hm ht
  refine ⟨d,hl,hu,c,?_⟩
  intro F k
  have hd : (d:ℤ) = (T:ℤ)^4+(T:ℤ)^3+(T:ℤ)^2+T+1 := by
    unfold d
    push_cast
    rfl
  have hT : (T:ℤ)-1 = (m:ℤ)*t := by
    unfold T
    push_cast
    ring
  have hF (n : ℕ) : F n = quarticF T d n := by
    simp only [F, fiveSpike, s, w, quarticF, T, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  obtain ⟨v,hv⟩ := quartic_identity T d hd k
  rw [hT] at hv
  rw [Int.modEq_iff_dvd, Fin.sum_univ_three]
  refine ⟨-(t:ℤ)*v, ?_⟩
  simp +decide only [c, if_true, if_false, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    hF, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul]
  linear_combination -hv

end TongWorld.ArithmeticCuts
