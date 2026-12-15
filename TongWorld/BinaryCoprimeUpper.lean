import TongWorld.BinaryUpper

/-! # A coprime binary numerator with squared error 3d + m² -/

namespace TongWorld.ArithmeticCuts

private def binaryDefect (a m : ℤ) (i j k : Fin 2) : ℤ :=
  if i.val+j.val+k.val = 2 then a else if i.val+j.val+k.val = 3 then m else 0

/-- At modulus m only the zero triple survives. Modulo a² use a
square-zero parameter κ with mκ = a, and lift each factor separately. -/
private theorem binary_coprime_lift {a m : ℤ} (ha : a ≡ 1 [ZMOD m])
    (hc : IsCoprime m (a^2)) :
    ∃ u v : Fin 2 → ℤ, ∀ i j k, m*a^2 ∣
      a^2 * (if cyclicDecoder i j = k then 1 else 0) - binaryDefect a m i j k - u i*v j*v k := by
  obtain ⟨n,hn⟩ := ha.symm.dvd
  let κ := -a*n
  let P (i : Fin 2) : ℤ := if i = 0 then 1 else 0
  let W (i : Fin 2) : ℤ := if i = 0 then κ else 1
  let v (i : Fin 2) := a^2*P i + (1-a^2)*W i
  have hA : a^2 ≡ 1 [ZMOD m] := by simpa using ha.pow 2
  have hM : m ≡ 0 [ZMOD m] := (dvd_refl m).modEq_zero_int
  have hD : a^2 ≡ 0 [ZMOD a^2] := (dvd_refl _).modEq_zero_int
  have hm (i : Fin 2) : v i ≡ P i [ZMOD m] := by
    simpa only [v,one_mul,sub_self,zero_mul,add_zero] using
      (hA.mul_right (P i)).add ((hA.sub_left 1).mul_right (W i))
  have hd (i : Fin 2) : v i ≡ W i [ZMOD a^2] := by
    simpa only [v,zero_mul,sub_zero,one_mul,zero_add] using
      (hD.mul_right (P i)).add ((hD.sub_left 1).mul_right (W i))
  have hk : -m*κ ≡ -a [ZMOD a^2] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1,?_⟩
    unfold κ
    linear_combination a*hn
  have hk₂ : -m*κ*κ ≡ 0 [ZMOD a^2] :=
    Int.modEq_zero_iff_dvd.mpr ⟨-m*n^2,by unfold κ; ring⟩
  have hk₃ : -m*κ*κ*κ ≡ 0 [ZMOD a^2] := by simpa using hk₂.mul_right κ
  refine ⟨fun i => (a^2-m)*v i,v,fun i j k => hc.mul_dvd ?_ ?_⟩
  · have h₁ : (a^2-m)*v i*v j*v k ≡ P i*P j*P k [ZMOD m] := by
      simpa using (((hA.sub hM).mul (hm i)).mul (hm j)).mul (hm k)
    apply Int.ModEq.dvd
    refine h₁.trans ?_
    have hzero : 0 ≡ a^2-a [ZMOD m] := by simpa using (hA.sub ha).symm
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [binaryDefect,cyclicDecoder,P] <;>
      first | exact hzero | exact hA.symm | exact hM.neg.symm.trans (by simp)
  · have h₁ : (a^2-m)*v i*v j*v k ≡ -m*W i*W j*W k [ZMOD a^2] := by
      simpa using (((hD.sub_right m).mul (hd i)).mul (hd j)).mul (hd k)
    apply Int.ModEq.dvd
    refine h₁.trans (Int.ModEq.trans ?_
      (((hD.mul_right (if cyclicDecoder i j = k then 1 else 0)).sub_right
        (binaryDefect a m i j k)).symm))
    simp only [neg_mul,Int.neg_modEq_neg] at hk hk₂ hk₃
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [binaryDefect,W] <;> first | exact hk | exact hk₂ | exact hk₃

variable {m a : ℕ} {ε : ℝ}

/-- Either sign of the square root can realize the three nonzero pair defects. -/
theorem binary_coprime_signed_upper {t : ℤ} (hm : 2 ≤ m) (ha : 0 < a)
    (ht : t^2 = (a:ℤ)^2) (hmod : t ≡ 1 [ZMOD (m:ℤ)])
    (herr : 3*(a:ℝ)^2+(m:ℝ)^2 ≤ 4*((a:ℝ)^2)^2*ε^2) :
    CyclicFeasible 2 m (a^2) ε ∧ Nat.Coprime (a^2) m := by
  have hA : a^2 ≡ 1 [MOD m] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [ht,Int.natCast_pow,Int.natCast_one,one_pow] using hmod.pow 2
  have hc : Nat.Coprime (a^2) m := by
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,
      show a^2 % m = 1 from Eq.trans hA (Nat.mod_eq_of_lt hm),
      Nat.gcd_one_left]
  have hc' : IsCoprime (m:ℤ) (t^2) := by simpa [ht] using hc.symm.isCoprime
  obtain ⟨u,v,h⟩ := binary_coprime_lift hmod hc'
  simp only [ht] at h
  choose G hG using h
  let E (i j k : Fin 2) := (binaryDefect t m i j k : ℝ)/(a:ℝ)^2
  refine ⟨⟨by positivity,fun i => u i,fun j => v j,fun k => (v k:ℝ)/(a:ℝ)^2,
    fun i j k => u i*v j*v k,G,E,?_,?_,?_⟩,hc⟩
  · intro i j k
    simp only [← mul_div_assoc,Int.cast_mul,Nat.cast_pow]
  · intro i j k
    have hh := congrArg (Int.cast : ℤ → ℝ) (hG i j k)
    simp only [Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_natCast,Int.cast_mul,
      Int.cast_pow,Int.cast_sub] at hh
    unfold E
    field_simp
    split_ifs at hh ⊢ <;> linarith only [hh]
  · have he : (∑ i, ∑ j, ∑ k, (E i j k)^2) =
        (3*(a:ℝ)^2+(m:ℝ)^2)/((a:ℝ)^2)^2 := by
      have ht' : (t:ℝ)^2 = (a:ℝ)^2 := by exact_mod_cast ht
      norm_num [Fin.sum_univ_two,E,binaryDefect,div_pow,ht']
      ring
    rw [he,div_le_iff₀ (by positivity),Nat.cast_ofNat]
    linarith only [herr]

theorem binary_coprime_upper (_hm : 2 ≤ m) (ha : 0 < a) (hmod : a ≡ 1 [MOD m])
    (herr : 3*(a:ℝ)^2+(m:ℝ)^2 ≤ 4*((a:ℝ)^2)^2*ε^2) :
    CyclicFeasible 2 m (a^2) ε ∧ Nat.Coprime (a^2) m :=
  binary_coprime_signed_upper _hm ha rfl (Int.natCast_modEq_iff.mpr hmod) herr

end TongWorld.ArithmeticCuts
