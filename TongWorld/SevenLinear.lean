import TongWorld.SevenOps
import TongWorld.CycleCRT

/-! # Varying the denominator of a cubic–quartic decomposition -/

namespace TongWorld.ArithmeticCuts

variable {m d₀ : ℕ}

private theorem cubic_rule (a b c : ℤ) (F : ℕ → ℤ)
    (h : ∀ k, (m:ℤ) ∣ sevenC a b c F k) :
    ∃ r : Fin 3 → ℤ, ∀ k, F (k+3) ≡ ∑ i, r i * F (k+i.val) [ZMOD (m:ℤ)] := by
  refine ⟨![-c,-b,-a],fun k => ?_⟩
  rw [Int.modEq_iff_dvd,Fin.sum_univ_three]
  simp
  convert dvd_neg.mpr (h k) using 1
  unfold sevenC
  ring

private theorem quartic_rule (u v w : ℤ) (F : ℕ → ℤ)
    (h : ∀ k, (m:ℤ) ∣ sevenQ u v w 1 F k) :
    ∃ r : Fin 4 → ℤ, ∀ k, F (k+4) ≡ ∑ i, r i * F (k+i.val) [ZMOD (m:ℤ)] := by
  refine ⟨![-1,-w,-v,-u],fun k => ?_⟩
  rw [Int.modEq_iff_dvd,Fin.sum_univ_four]
  simp [show (3:Fin 4).val=3 from rfl]
  convert dvd_neg.mpr (h k) using 1
  unfold sevenQ
  ring

private theorem cubic_mod {a b c : ℤ} {s F : ℕ → ℤ}
    (h : ∀ k, (m:ℤ) ∣ F k - s k) (hs : ∀ k, sevenC a b c s k = 0) :
    ∀ k, (m:ℤ) ∣ sevenC a b c F k := by
  intro k
  have eq (j : ℕ) : (F j:ZMod m) = s j := by
    simpa only [Int.cast_sub,sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (h j)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [sevenC,Int.cast_mul,Int.cast_add,Int.cast_zero,eq] using
    congrArg (Int.cast : ℤ → ZMod m) (hs k)

private theorem quartic_mod {u v w : ℤ} {f F : ℕ → ℤ}
    (h : ∀ k, (m:ℤ) ∣ F k - f k) (hf : ∀ k, sevenQ u v w 1 f k = 0) :
    ∀ k, (m:ℤ) ∣ sevenQ u v w 1 F k := by
  intro k
  have eq (j : ℕ) : (F j:ZMod m) = f j := by
    simpa only [Int.cast_sub,sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (h j)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [sevenQ,Int.cast_mul,Int.cast_add,Int.cast_zero,eq] using
    congrArg (Int.cast : ℤ → ZMod m) (hf k)

variable (a b c : ℤ) (u v w : ℕ) (s f : ℕ → ℤ)
    (hs : ∀ k, sevenC a b c s k = 0) (hf : ∀ k, sevenQ u v w 1 f k = 0)
    (h0 : ∀ k, ((m*d₀:ℕ):ℤ) ∣ (d₀:ℤ)*cycleSpike 7 k - s k - f k)

include hs hf h0 in
/-- Modulo the moving factor the error satisfies the cubic. Modulo
the fixed factor the numerator itself satisfies the quartic. -/
theorem seven_linear_grid (hm : 2 ≤ m) (hd : 0 < d₀) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^1 ∧
      MultiFeasible (fun i j : ZMod 7 => i+j) m 4 d (B/(t:ℝ)^1) := by
  let K := m*d₀
  have hK : 1 ≤ K := Nat.mul_pos (by omega) hd
  refine ⟨d₀*(1+K),cycle_growth (n := 7) hm (by decide : 0 < 4) 1 0 (fun _ => s) _ ?_⟩
  intro t ht
  let D := 1+K*t
  have hD : D ≤ (1+K)*t := by rw [add_mul,one_mul]; unfold D; omega
  have hT : t ≤ D := (Nat.le_mul_of_pos_left t hK).trans (Nat.le_add_left _ _)
  refine ⟨d₀*D,by simpa using hT.trans (Nat.le_mul_of_pos_left D hd),
    by simpa [mul_assoc] using Nat.mul_le_mul_left d₀ hD,?_⟩
  let F (i : ℕ) := (↑(d₀*D:ℕ):ℤ)*cycleSpike 7 i - s i
  have hcop : Nat.Coprime K D := by
    unfold D
    apply Nat.Coprime.symm
    rw [← ZMod.isUnit_iff_coprime]
    simp [ZMod.natCast_self]
  have hr : ∃ r : Fin 4 → ℤ, ∀ k, F (k+4) ≡
      ∑ i, r i * F (k+i.val) [ZMOD ((K*D:ℕ):ℤ)] := by
    refine cycle_crt hcop F (quartic_rule u v w F (quartic_mod ?_ hf)) ?_
    · intro k
      obtain ⟨b,hb⟩ := h0 k
      refine ⟨b+(d₀:ℤ)*t*cycleSpike 7 k,?_⟩
      unfold F D K
      push_cast at hb ⊢
      linear_combination hb
    · refine ⟨![0,-c,-b,-a],fun k => ?_⟩
      have h := hs (k+1)
      rw [Int.modEq_iff_dvd,Fin.sum_univ_four]
      refine ⟨-(d₀:ℤ)*sevenC a b c (cycleSpike 7) (k+1),?_⟩
      simp [show (3:Fin 4).val=3 from rfl,F,sevenC,Nat.add_assoc] at h ⊢
      linear_combination h
  have hsv (k : ℕ) : (∑ i : Fin (0+1), (t:ℤ)^i.val * s k) = s k := by
    rw [Fin.sum_univ_one]
    simp
  dsimp only
  simp only [hsv]
  simpa only [F,K,Nat.mul_assoc] using hr

private theorem quartic_scale (u v w K t : ℕ) (hK : 1 ≤ K) (ht : 1 ≤ t) :
    let T := K*t
    let D := T^4 + u*T^3 + v*T^2 + w*T + 1
    t^4 ≤ D ∧ D ≤ (u+v+w+2)*K^4*t^4 := by
  intro T D
  have h₁ : t ≤ T := Nat.le_mul_of_pos_left t hK
  have hT := ht.trans h₁
  have h₂ := Nat.pow_le_pow_right hT (by decide : 2 ≤ 4)
  have h₃ := Nat.pow_le_pow_right hT (by decide : 3 ≤ 4)
  have h₄ : T ≤ T^4 := by simpa using Nat.pow_le_pow_right hT (by decide : 1 ≤ 4)
  refine ⟨(Nat.pow_le_pow_left h₁ 4).trans (by unfold D; omega),?_⟩
  rw [mul_assoc,← mul_pow]
  change D ≤ (u+v+w+2)*T^4
  have h₅ := Nat.mul_le_mul_left u h₃
  have h₆ := Nat.mul_le_mul_left v h₂
  have h₇ := Nat.mul_le_mul_left w h₄
  unfold D
  simp only [add_mul]
  omega

include hs hf h0 in
/-- At rank three apply the divided difference of the quartic to a
shifted version of its solution. The unit constant term lets the
solution extend one step backward over the integers. -/
theorem seven_quartic_grid (hm : 2 ≤ m) (hd : 0 < d₀) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^4 ∧
      MultiFeasible (fun i j : ZMod 7 => i+j) m 3 d (B/(t:ℝ)^3) := by
  let K := m*d₀
  have hK : 1 ≤ K := Nat.mul_pos (by omega) hd
  let g (k : ℕ) := -(f (k+3) + (u:ℤ)*f (k+2) + (v:ℤ)*f (k+1) + (w:ℤ)*f k)
  have hg (k : ℕ) : g (k+1) = f k := by
    have h := hf k
    simp only [g,sevenQ,Nat.add_assoc,Nat.reduceAdd] at h ⊢
    linear_combination -h
  let coeff (i : Fin 2) (k : ℕ) := if i = 0 then f k else -(K:ℤ)*g k
  refine ⟨d₀*((u+v+w+2)*K^4),cycle_growth (n := 7) hm (by decide : 0 < 3) 3 1 coeff _ ?_⟩
  intro t ht
  let T := K*t
  let D := T^4 + u*T^3 + v*T^2 + w*T + 1
  obtain ⟨hlo,hhi⟩ := quartic_scale u v w K t hK ht
  refine ⟨d₀*D,hlo.trans (Nat.le_mul_of_pos_left _ hd),
    by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left d₀ hhi,?_⟩
  let F (k : ℕ) := (↑(d₀*D:ℕ):ℤ)*cycleSpike 7 k - (f k - (T:ℤ)*g k)
  have hT : (T:ZMod K) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd T K).mpr (dvd_mul_right _ _)
  have hD : (D:ZMod K) = 1 := by simp [D,hT]
  have hcop : Nat.Coprime K D := by
    rw [Nat.coprime_comm,← ZMod.isUnit_iff_coprime,hD]
    exact isUnit_one
  have hF (k : ℕ) : (K:ℤ) ∣ F k - s k := by
    have hdv : (K:ℤ) ∣ (d₀:ℤ)*cycleSpike 7 k - s k - f k := h0 k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdv ⊢
    unfold F
    push_cast at hdv ⊢
    rw [hT,hD]
    linear_combination hdv
  let A := (T:ℤ)+u
  let B := (T:ℤ)^2 + (u:ℤ)*T + v
  let C := (T:ℤ)^3 + (u:ℤ)*T^2 + (v:ℤ)*T + w
  have hQ (k : ℕ) : (D:ℤ) ∣ sevenC A B C F k := by
    refine ⟨(d₀:ℤ)*sevenC A B C (cycleSpike 7) k + g k,?_⟩
    have hD' : (D:ℤ) = (T:ℤ)^4 + (u:ℤ)*T^3 + (v:ℤ)*T^2 + (w:ℤ)*T + 1 := by
      unfold D
      push_cast
      rfl
    have he : g k = -(f (k+3) + (u:ℤ)*f (k+2) + (v:ℤ)*f (k+1) + (w:ℤ)*f k) := rfl
    simp only [sevenC,F,show k+3=k+2+1 from rfl,show k+2=k+1+1 from rfl,hg,
      Nat.cast_mul,A,B,C]
    rw [hD',he]
    ring
  have hr := cycle_crt hcop F (cubic_rule a b c F (cubic_mod hF hs)) (cubic_rule A B C F hQ)
  have he (k : ℕ) : (∑ i : Fin (1+1), (t:ℤ)^i.val * coeff i k) = f k - (T:ℤ)*g k := by
    rw [Fin.sum_univ_two]
    simp only [coeff,if_true,one_ne_zero,if_false,Fin.val_zero,Fin.val_one,pow_zero,pow_one,
      T,Nat.cast_mul]
    ring
  dsimp only
  simp only [he]
  simpa only [F,K,Nat.mul_assoc] using hr

end TongWorld.ArithmeticCuts
