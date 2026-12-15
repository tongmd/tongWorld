import TongWorld.CutIntegral

/-! # A principal two-by-two test for an integral error of cost at most two -/

namespace TongWorld.ArithmeticCuts
variable {m d : ℕ} (F : Matrix (Fin 3) (Fin 3) ℤ)

private theorem three_det_dvd (K : Matrix (Fin 3) (Fin 3) ℤ)
    (h : ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K).det = 0) :
    (m:ℤ)*d ∣ ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F).det := by
  let B := (d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F
  let A := B - ((m:ℤ)*d) • K
  let f := Int.castRingHom (ZMod (m*d))
  have he : f.mapMatrix A = f.mapMatrix B := by
    ext i j
    change (A i j : ZMod (m*d)) = (B i j : ZMod (m*d))
    dsimp only [A,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Int.cast_sub,Int.cast_mul,← Nat.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,sub_zero]
  rw [← Nat.cast_mul]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (m*d)).mp
  change f B.det = 0
  rw [RingHom.map_det,← he,← RingHom.map_det,show A.det = 0 from h,map_zero]

private theorem three_missing_row (he : (∑ i, ∑ j, F i j ^ 2) ≤ 2) :
    ∃ i, ∀ j, F i j = 0 := by
  by_contra! h
  have row (i : Fin 3) : 1 ≤ ∑ j, F i j ^ 2 := by
    obtain ⟨j,hj⟩ := h i
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => F i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    rw [one_le_sq_iff_one_le_abs]
    exact Int.one_le_abs hj
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  norm_num at ht
  omega

/-- Expanding along an error-free row cancels the factor d in the modulus md. -/
theorem three_corner (K : Matrix (Fin 3) (Fin 3) ℤ) (hd : 0 < d)
    (he : (∑ i, ∑ j, F i j ^ 2) ≤ 2)
    (h : ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F - ((m:ℤ)*d) • K).det = 0) :
    ∃ i j, i ≠ j ∧ (F i i)^2 + (F i j)^2 + (F j i)^2 + (F j j)^2 ≤ 2 ∧
      (m:ℤ) ∣ ((d:ℤ)-F i i)*((d:ℤ)-F j j) - F i j * F j i := by
  have hdiv := three_det_dvd F K h
  obtain ⟨r,hr⟩ := three_missing_row F he
  obtain ⟨i,j,hij,heq⟩ : ∃ i j, i ≠ j ∧
      ((d:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - F).det =
        (((d:ℤ)-F i i)*((d:ℤ)-F j j) - F i j * F j i)*d := by
    fin_cases r
    · refine ⟨1,2,by decide,?_⟩
      change ∀ j, F 0 j = 0 at hr
      simp only [Matrix.det_fin_three,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,hr]
      simp (config := {decide := true})
      ring
    · refine ⟨0,2,by decide,?_⟩
      change ∀ j, F 1 j = 0 at hr
      simp only [Matrix.det_fin_three,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,hr]
      simp (config := {decide := true})
      ring
    · refine ⟨0,1,by decide,?_⟩
      change ∀ j, F 2 j = 0 at hr
      simp only [Matrix.det_fin_three,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,hr]
      simp (config := {decide := true})
      ring
  rw [heq] at hdiv
  refine ⟨i,j,hij,?_, (mul_dvd_mul_iff_right (by positivity : (d:ℤ) ≠ 0)).mp hdiv⟩
  let T : Finset (Fin 3) := {i,j}
  have hlo : (∑ a ∈ T, ∑ b ∈ T, F a b ^ 2) ≤ 2 := by
    calc
      _ ≤ ∑ a ∈ T, ∑ b, F a b ^ 2 := Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ ∑ a, ∑ b, F a b ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ ≤ _ := he
  simpa [T,hij,add_assoc] using hlo

/-- Two nonzero diagonal entries exhaust the error budget. -/
theorem three_diagonal (he : (∑ i, ∑ j, F i j ^ 2) ≤ 2)
    {i j : Fin 3} (hij : i ≠ j) (hi : F i i ≠ 0) (hj : F j j ≠ 0) :
    (F i i = 1 ∨ F i i = -1) ∧
      ∀ x y, F x y ≠ 0 → (x,y) = (i,i) ∨ (x,y) = (j,j) := by
  let f (a : Fin 3 × Fin 3) := F a.1 a.2 ^ 2
  have hb (S : Finset (Fin 3 × Fin 3)) : ∑ a ∈ S, f a ≤ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [Fintype.sum_prod_type]
    exact he
  constructor
  · have hu := hb {(i,i)}
    simp only [f,Finset.sum_singleton] at hu
    by_contra! hn
    rcases (show F i i ≤ -2 ∨ 2 ≤ F i i by omega) with h|h <;> nlinarith
  intro x y hx
  by_contra! h
  have hu := hb {(x,y),(i,i),(j,j)}
  have h₁ : (x,y) ∉ ({(i,i),(j,j)} : Finset (Fin 3 × Fin 3)) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using h
  have h₂ : (i,i) ∉ ({(j,j)} : Finset (Fin 3 × Fin 3)) := by simp [hij]
  rw [Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_singleton] at hu
  have pos (u v : Fin 3) (ht : F u v ≠ 0) : 1 ≤ f (u,v) := by
    unfold f
    rw [one_le_sq_iff_one_le_abs]
    exact Int.one_le_abs ht
  linarith only [hu,pos x y hx,pos i i hi,pos j j hj]

end TongWorld.ArithmeticCuts
