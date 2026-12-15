import TongWorld.BinaryLower

/-! # The binary addition tensor with even modulus and odd denominator

Each pair of occupied vertices of the same residual parity forces its face
determinant to be a nonzero multiple of the denominator. There are either
two disjoint such faces or three meeting at an unoccupied vertex.
-/

namespace TongWorld.ArithmeticCuts

variable {m d : ℕ} {ε : ℝ}

theorem binary_face_det (hm : Even m) (hd : Odd d) {x y u v P Q R S : ℤ}
    (h : ((d:ℤ)*(1-(m:ℤ)*P)-x)*((d:ℤ)*(1-(m:ℤ)*Q)-y) =
      ((d:ℤ)*(0-(m:ℤ)*R)-u)*((d:ℤ)*(0-(m:ℤ)*S)-v))
    (hxy : x % 2 = y % 2) : (d:ℤ) ≤ |x*y-u*v| := by
  let K := (d:ℤ)*(P+Q-(m:ℤ)*P*Q+(m:ℤ)*R*S)-x*Q-y*P+u*S+v*R
  have hdet : x*y-u*v = (d:ℤ)*((m:ℤ)*K-((d:ℤ)-(x+y))) := by
    unfold K
    linear_combination h
  obtain ⟨n,hn⟩ := hm
  obtain ⟨k,hk⟩ := hd
  have hmK : (m:ℤ)*K % 2 = 0 := by
    rw [Int.mul_emod,show (m:ℤ) % 2 = 0 by omega,zero_mul]
    rfl
  have hne : x*y-u*v ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (by omega) (by omega)
  exact Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr ⟨_,hdet⟩)

private theorem odd_face_cost {x y u v D : ℤ} (h : D ≤ |x*y-u*v|) :
    2*D ≤ x^2+y^2+u^2+v^2 ∧ 4*D ≤ 2*x^2+2*y^2+4*u^2+v^2 := by
  rcases le_abs.mp h with h|h
  · constructor
    · nlinarith only [h,sq_nonneg (x-y),sq_nonneg (u+v)]
    · nlinarith only [h,sq_nonneg (x-y),sq_nonneg (2*u+v)]
  · constructor
    · nlinarith only [h,sq_nonneg (x+y),sq_nonneg (u-v)]
    · nlinarith only [h,sq_nonneg (x+y),sq_nonneg (2*u-v)]

private theorem odd_triangle_cost {x y z X Y Z W D : ℤ}
    (hxy : D ≤ |x*y-Z*W|) (hxz : D ≤ |x*z-Y*W|) (hyz : D ≤ |y*z-X*W|) :
    3*D ≤ x^2+y^2+z^2+X^2+Y^2+Z^2+W^2 := by
  linarith only [(odd_face_cost hxy).2,(odd_face_cost hxz).2,(odd_face_cost hyz).2,sq_nonneg W]

private theorem odd_faces {x y z w X Y Z W D : ℤ} (hd : 0 < D)
    (hxy : x%2=y%2 → D ≤ |x*y-Z*W|)
    (hxz : x%2=z%2 → D ≤ |x*z-Y*W|)
    (hxw : x%2=w%2 → D ≤ |x*w-Y*Z|)
    (hyz : y%2=z%2 → D ≤ |y*z-X*W|)
    (hyw : y%2=w%2 → D ≤ |y*w-X*Z|)
    (hzw : z%2=w%2 → D ≤ |z*w-X*Y|) :
    3*D ≤ x^2+y^2+z^2+w^2+X^2+Y^2+Z^2+W^2 ∧
      (4*D ≤ x^2+y^2+z^2+w^2+X^2+Y^2+Z^2+W^2 ∨ (x%2=y%2 ∧ x%2=z%2) ∨
      (x%2=y%2 ∧ x%2=w%2) ∨ (x%2=z%2 ∧ x%2=w%2) ∨ (y%2=z%2 ∧ y%2=w%2)) := by
  have cases : (x%2=y%2 ∧ z%2=w%2) ∨ (x%2=z%2 ∧ y%2=w%2) ∨
      (x%2=w%2 ∧ y%2=z%2) ∨ (x%2=y%2 ∧ x%2=z%2) ∨
      (x%2=y%2 ∧ x%2=w%2) ∨ (x%2=z%2 ∧ x%2=w%2) ∨ (y%2=z%2 ∧ y%2=w%2) := by omega
  rcases cases with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · have h4 : 4*D ≤ x^2+y^2+z^2+w^2+X^2+Y^2+Z^2+W^2 := by
      linarith only [(odd_face_cost (hxy a)).1,(odd_face_cost (hzw b)).1]
    exact ⟨by linarith only [h4,hd], Or.inl h4⟩
  · have h4 : 4*D ≤ x^2+y^2+z^2+w^2+X^2+Y^2+Z^2+W^2 := by
      linarith only [(odd_face_cost (hxz a)).1,(odd_face_cost (hyw b)).1]
    exact ⟨by linarith only [h4,hd], Or.inl h4⟩
  · have h4 : 4*D ≤ x^2+y^2+z^2+w^2+X^2+Y^2+Z^2+W^2 := by
      linarith only [(odd_face_cost (hxw a)).1,(odd_face_cost (hyz b)).1]
    exact ⟨by linarith only [h4,hd], Or.inl h4⟩
  · refine ⟨?_, Or.inr (Or.inl ⟨a,b⟩)⟩
    linarith only [odd_triangle_cost (hxy a) (hxz b) (hyz (a.symm.trans b)),sq_nonneg w]
  · refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨a,b⟩))⟩
    have h := hxy a
    rw [mul_comm Z W] at h
    linarith only [odd_triangle_cost h (hxw b) (hyw (a.symm.trans b)),sq_nonneg z]
  · refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b⟩)))⟩
    have h := hxz a
    have h' := hxw b
    rw [mul_comm Y W] at h
    rw [mul_comm Y Z] at h'
    linarith only [odd_triangle_cost h h' (hzw (a.symm.trans b)),sq_nonneg y]
  · refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨a,b⟩)))⟩
    have h := hyz a
    have h' := hyw b
    have h'' := hzw (a.symm.trans b)
    rw [mul_comm X W] at h
    rw [mul_comm X Z] at h'
    rw [mul_comm X Y] at h''
    linarith only [odd_triangle_cost h h' h'',sq_nonneg x]

/-- Below four units per denominator, three occupied vertices share
a parity. Translate the fourth occupied vertex to the origin. -/
theorem binary_parity (hm : Even m) (hd : Odd d)
    (F G : BinaryEntry → ℤ) (a b c : Fin 2 → ℤ)
    (h : ∀ i j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G (i,j,k)) - F (i,j,k)
        = a i*b j*c k) : 3*(d:ℤ) ≤ ∑ x, F x^2 ∧
      (4*(d:ℤ) ≤ ∑ x, F x^2 ∨ ∃ i j : Fin 2,
        F (i,j+1,i+j+1)%2 = F (i+1,j,i+j+1)%2 ∧
        F (i,j+1,i+j+1)%2 = F (i+1,j+1,i+j)%2) := by
  let A : BinaryEntry → ℤ := fun x => a x.1*b x.2.1*c x.2.2
  have face (x y u v : BinaryEntry)
      (hx : x.1+x.2.1=x.2.2) (hy : y.1+y.2.1=y.2.2)
      (hx' : u.1+u.2.1≠u.2.2) (hy' : v.1+v.2.1≠v.2.2)
      (he : A x*A y = A u*A v) :
      F x%2=F y%2 → (d:ℤ) ≤ |F x*F y-F u*F v| := by
    have e (s : BinaryEntry) : A s =
        (d:ℤ)*((if s.1+s.2.1=s.2.2 then 1 else 0) - (m:ℤ)*G s) - F s := (h _ _ _).symm
    rw [e,e,e,e,if_pos hx,if_pos hy,if_neg hx',if_neg hy'] at he
    exact binary_face_det hm hd he
  have hd' : (0:ℤ) < d := by obtain ⟨k,hk⟩ := hd; omega
  have h₁ := face (0,0,0) (0,1,1) (0,1,0) (0,0,1)
    (by decide) (by decide) (by decide) (by decide) (by simp only [A]; ring)
  have h₂ := face (0,0,0) (1,0,1) (1,0,0) (0,0,1)
    (by decide) (by decide) (by decide) (by decide) (by simp only [A]; ring)
  have h₃ := face (0,0,0) (1,1,0) (1,0,0) (0,1,0)
    (by decide) (by decide) (by decide) (by decide) (by simp only [A]; ring)
  have h₄ := face (0,1,1) (1,0,1) (1,1,1) (0,0,1)
    (by decide) (by decide) (by decide) (by decide) (by simp only [A]; ring)
  have h₅ := face (0,1,1) (1,1,0) (1,1,1) (0,1,0)
    (by decide) (by decide) (by decide) (by decide) (by simp only [A]; ring)
  have h₆ := face (1,0,1) (1,1,0) (1,1,1) (1,0,0)
    (by decide) (by decide) (by decide) (by decide) (by simp only [A]; ring)
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  obtain ⟨hb,ht⟩ := odd_faces hd' h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨hb.trans_eq (by ring),?_⟩
  rcases ht with h4 | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · exact Or.inl (h4.trans_eq (by ring))
  · exact Or.inr ⟨1,1,q.symm.trans p,q.symm⟩
  · exact Or.inr ⟨1,0,q.symm,q.symm.trans p⟩
  · exact Or.inr ⟨0,1,q,p⟩
  · exact Or.inr ⟨0,0,p,q⟩

/-- An odd denominator at an even modulus costs at least three times its
value in the squared energy of the integral residual. -/
theorem binary_odd_energy (hm : Even m) (hd : Odd d)
    (F G : BinaryEntry → ℤ) (a b c : Fin 2 → ℤ)
    (h : ∀ i j k, (d:ℤ)*((if i+j=k then 1 else 0) - (m:ℤ)*G (i,j,k)) - F (i,j,k)
        = a i*b j*c k) : 3*(d:ℤ) ≤ ∑ x, F x^2 := by
  exact (binary_parity hm hd F G a b c h).1

/-- A sharp, tolerance-independent lower bound on the normalized
denominator in the even-modulus coprime regime. -/
theorem binary_odd_lower (hm : Even m) (hd : Odd d) (hf : CyclicFeasible 2 m d ε) :
    (3:ℝ)/4 ≤ (d:ℝ)*ε^2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hf.1
  obtain ⟨F,G,a,b,c,hE,h⟩ := binary_residual hf
  have hL : 3*(d:ℝ) ≤ ((∑ x, F x^2 : ℤ):ℝ) := by exact_mod_cast binary_odd_energy hm hd F G a b c h
  apply le_of_mul_le_mul_left _ hd'
  linarith only [hL,hE]

end TongWorld.ArithmeticCuts
