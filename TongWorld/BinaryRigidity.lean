import TongWorld.BinaryLower

/-! # The two residues at the first binary energy level -/

namespace TongWorld.ArithmeticCuts

variable {m d : ℕ} {ε : ℝ}

/-- Eight nonzero integer entries of squared norm below eleven are all units. -/
theorem binary_units (F : BinaryEntry → ℤ) (hn : ∀ x, F x ≠ 0) (hs : (∑ x, F x^2) < 11) :
    ∀ x, |F x| = 1 := by
  have hpos (x) : 0 ≤ F x^2 - 1 :=
    sub_nonneg.mpr ((one_le_sq_iff_one_le_abs (F x)).mpr (Int.one_le_abs (hn x)))
  intro x
  have hl := Finset.single_le_sum (s := Finset.univ) (f := fun i => F i^2 - 1)
    (fun i _ => hpos i) (Finset.mem_univ x)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ] at hl
  have hcard : Fintype.card BinaryEntry = 8 := by decide
  rw [hcard,show (8:ℕ) • (1:ℤ) = 8 by decide] at hl
  by_contra hne
  have h2 : 2 ≤ |F x| := by have := Int.one_le_abs (hn x); omega
  have h4 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) h2 2
  rw [sq_abs] at h4
  change F x^2 - 1 ≤ _ at hl
  norm_num at h4
  omega

private theorem binary_face_sum (hd : 6 ≤ d) {x y u v P Q R S : ℤ}
    (hx : |x| = 1) (hy : |y| = 1) (hu : |u| = 1) (hv : |v| = 1)
    (h : ((d:ℤ)*(1-(m:ℤ)*P)-x)*((d:ℤ)*(1-(m:ℤ)*Q)-y) =
      ((d:ℤ)*(0-(m:ℤ)*R)-u)*((d:ℤ)*(0-(m:ℤ)*S)-v)) :
    (m:ℤ) ∣ (d:ℤ)-(x+y) := by
  let K := (d:ℤ)*(P+Q-(m:ℤ)*P*Q+(m:ℤ)*R*S)-x*Q-y*P+u*S+v*R
  have hdet : x*y-u*v = (d:ℤ)*((m:ℤ)*K-((d:ℤ)-(x+y))) := by
    unfold K
    linear_combination h
  have hz : x*y-u*v = 0 := by
    by_contra hne
    have hle := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr
      (show (d:ℤ) ∣ x*y-u*v from ⟨_,hdet⟩))
    have hh := abs_sub (x*y) (u*v)
    rw [abs_mul,abs_mul,hx,hy,hu,hv] at hh
    omega
  rw [hz] at hdet
  have hh := (mul_eq_zero.mp hdet.symm).resolve_left (by omega)
  exact ⟨K, (sub_eq_zero.mp hh).symm⟩

/-- Each face determines the sum of the errors at its two occupied entries
modulo m. Three such faces form a triangle on the support. -/
theorem binary_signed_residue (hd : 6 ≤ d)
    (F G : BinaryEntry → ℤ) (a b c : Fin 2 → ℤ)
    (h : ∀ i j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G (i,j,k)) - F (i,j,k)
        = a i*b j*c k) (hu : ∀ x, |F x| = 1) :
    (m:ℤ) ∣ (d:ℤ)-2 ∨ (m:ℤ) ∣ (d:ℤ)+2 := by
  let A : BinaryEntry → ℤ := fun x => a x.1*b x.2.1*c x.2.2
  have face (x y u v : BinaryEntry)
      (hx : x.1+x.2.1=x.2.2) (hy : y.1+y.2.1=y.2.2)
      (hx' : u.1+u.2.1≠u.2.2) (hy' : v.1+v.2.1≠v.2.2)
      (he : A x*A y = A u*A v) : (m:ℤ) ∣ (d:ℤ)-(F x+F y) := by
    have e (s : BinaryEntry) : A s =
        (d:ℤ)*((if s.1+s.2.1=s.2.2 then 1 else 0) - (m:ℤ)*G s) - F s := (h _ _ _).symm
    rw [e,e,e,e,if_pos hx,if_pos hy,if_neg hx',if_neg hy'] at he
    exact binary_face_sum hd (hu x) (hu y) (hu u) (hu v) he
  have h₁ := face (0,0,0) (0,1,1) (0,0,1) (0,1,0)
    (by decide) (by decide) (by decide) (by decide) (by simp only [A]; ring)
  have h₂ := face (0,0,0) (1,0,1) (0,0,1) (1,0,0)
    (by decide) (by decide) (by decide) (by decide) (by simp only [A]; ring)
  have h₃ := face (0,1,1) (1,0,1) (0,0,1) (1,1,1)
    (by decide) (by decide) (by decide) (by decide) (by simp only [A]; ring)
  have hdiv : (m:ℤ) ∣ (d:ℤ)-2*F (0,0,0) := by
    convert dvd_sub (dvd_add h₁ h₂) h₃ using 1
    ring
  have hsign : F (0,0,0) = 1 ∨ F (0,0,0) = -1 := by
    have hh := hu (0,0,0)
    rw [abs_eq_max_neg] at hh
    omega
  rcases hsign with hs | hs
  · left
    simpa only [hs,mul_one] using hdiv
  · right
    simpa only [hs,mul_neg_one,sub_neg_eq_add] using hdiv

theorem binary_rigidity (hm : 2 ≤ m) (he : 0 < ε) (hu : ε ≤ 1/12)
    (hf : CyclicFeasible 2 m d ε) (hs : 4*(d:ℝ)^2*ε^2 < 11) :
    2 ≤ (d:ℝ)^2*ε^2 ∧ ((m:ℤ) ∣ (d:ℤ)-2 ∨ (m:ℤ) ∣ (d:ℤ)+2) := by
  refine ⟨binary_sharp_lower hm he hu hf,?_⟩
  have hd := binary_denominator_six hm he hu hf
  obtain ⟨F,G,a,b,c,hE,h⟩ := binary_residual hf
  have hl : (∑ x, F x^2) < 11 := by exact_mod_cast hE.trans_lt hs
  have hn := binary_full_support hm hd F G a b c h hl
  exact binary_signed_residue hd F G a b c h (binary_units F hn hl)

end TongWorld.ArithmeticCuts
