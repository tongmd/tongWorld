import TongWorld.ResidueModes

/-! # Integer multilinear maps on real CP lifts -/

namespace TongWorld.ArithmeticCuts

variable {I J K : Type*} [Fintype I] {T : I → I → I → ℤ}

private theorem mode_sum_comm {S : Type*} [AddCommMonoid S] [Fintype J]
    (f : I → I → I → J → S) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := by
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type',Finset.sum_comm]
  simp only [Fintype.sum_prod_type]

private theorem mode_product {S : Type*} [CommSemiring S] (a b c : I → S) :
    (∑ i, a i) * (∑ j, b j) * (∑ k, c k) = ∑ i, ∑ j, ∑ k, a i * b j * c k := by
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum _ _ (a i),Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _

private theorem mode_sum_congr {m : ℤ} {f g : I → ℤ}
    (h : ∀ i, f i ≡ g i [ZMOD m]) : (∑ i, f i) ≡ ∑ i, g i [ZMOD m] := by
  rw [Int.modEq_iff_dvd,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => (h i).dvd

theorem mode_change_congr {m : ℤ} {U : I → I → I → ℤ}
    {A B C D E F : J → I → ℤ} (h : ∀ i j k, T i j k ≡ U i j k [ZMOD m])
    (hA : ∀ x i, A x i ≡ D x i [ZMOD m]) (hB : ∀ y j, B y j ≡ E y j [ZMOD m])
    (hC : ∀ z k, C z k ≡ F z k [ZMOD m]) (x y z : J) :
    modeChange T A B C x y z ≡ modeChange U D E F x y z [ZMOD m] :=
  mode_sum_congr fun i => mode_sum_congr fun j => mode_sum_congr fun k =>
    (((hA x i).mul (hB y j)).mul (hC z k)).mul (h i j k)

theorem mode_cp_factors {R : ℕ} (a b c : Fin R → I → ℝ)
    (hu : ∀ i j k, ∑ l, a l i * b l j * c l k = (T i j k:ℝ))
    (A B C : J → I → ℤ) (x y z : J) :
    ∑ l, (∑ i, (A x i:ℝ)*a l i) * (∑ j, (B y j:ℝ)*b l j) * (∑ k, (C z k:ℝ)*c l k) =
      (modeChange T A B C x y z:ℝ) := by
  simp only [mode_product]
  simp only [modeChange,Int.cast_sum,Int.cast_mul,← hu,Finset.mul_sum,Finset.sum_mul]
  rw [mode_sum_comm (I := I)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ac_rfl

/-- Integral changes in the three modes act on the real factors separately. -/
theorem residue_cp_modes {M R : ℕ} (h : ResidueCP M R T) (A B C : J → I → ℤ) :
    ResidueCP M R (modeChange T A B C) := by
  obtain ⟨a,b,c,U,hu,hT⟩ := h
  refine ⟨fun l x => ∑ i, (A x i:ℝ)*a l i,fun l y => ∑ j, (B y j:ℝ)*b l j,
    fun l z => ∑ k, (C z k:ℝ)*c l k,modeChange U A B C,?_,
    mode_change_congr hT (fun _ _ => .refl _) (fun _ _ => .refl _) (fun _ _ => .refl _)⟩
  exact mode_cp_factors a b c hu A B C

/-- Successive changes of modes compose by three ordinary matrix products. -/
theorem mode_change_comp [Fintype J] (T : I → I → I → ℤ) (A B C : J → I → ℤ)
    (X Y Z : K → J → ℤ) :
    modeChange (modeChange T A B C) X Y Z = modeChange T
      (fun x i => ∑ j, X x j * A j i) (fun y i => ∑ j, Y y j * B j i)
      (fun z i => ∑ j, Z z j * C j i) := by
  funext x y z
  simp only [modeChange,mode_product]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type',← mode_sum_comm (I := I)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  ac_rfl

omit [Fintype I] in
/-- Choose a single integer matrix inducing the requested pair of maps. -/
private theorem mode_crt {m d : ℕ} (hc : Nat.Coprime m d) (A D : J → I → ℤ) :
    ∃ X : J → I → ℤ, (∀ i j, X i j ≡ A i j [ZMOD (m:ℤ)]) ∧
      ∀ i j, X i j ≡ D i j [ZMOD (d:ℤ)] := by
  obtain ⟨x,hx⟩ := Int.mod_coprime hc
  obtain ⟨y,hy⟩ := Int.mod_coprime hc.symm
  refine ⟨fun i j => (d:ℤ)*y*A i j + (m:ℤ)*x*D i j,fun i j => ?_,fun i j => ?_⟩
  · have h : (m:ℤ) ∣ (m:ℤ)*x*D i j := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    simpa only [one_mul,add_zero] using (hy.mul_right (A i j)).add h.modEq_zero_int
  · have h : (d:ℤ) ∣ (d:ℤ)*y*A i j := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    simpa only [one_mul,zero_add] using h.modEq_zero_int.add (hx.mul_right (D i j))

/-- The two changes of modes may be chosen independently at coprime moduli.
The same real CP lift supplies both, so the rank budget is unchanged. -/
theorem residue_cp_modes_crt {m d R : ℕ} (hc : Nat.Coprime m d) (h : ResidueCP (m*d) R T)
    (A B C D E F : J → I → ℤ) (U : J → J → J → ℤ)
    (h₁ : ∀ i j k, U i j k ≡ modeChange T A B C i j k [ZMOD (m:ℤ)])
    (h₂ : ∀ i j k, U i j k ≡ modeChange T D E F i j k [ZMOD (d:ℤ)]) :
    ResidueCP (m*d) R U := by
  obtain ⟨X,hA,hD⟩ := mode_crt hc A D
  obtain ⟨Y,hB,hE⟩ := mode_crt hc B E
  obtain ⟨Z,hC,hF⟩ := mode_crt hc C F
  obtain ⟨a,b,c,V,hV,hv⟩ := residue_cp_modes h X Y Z
  refine ⟨a,b,c,V,hV,fun i j k => (hv i j k).trans ?_⟩
  rw [Nat.cast_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc)).mp
  exact ⟨(mode_change_congr (fun _ _ _ => .refl _) hA hB hC i j k).trans (h₁ i j k).symm,
    (mode_change_congr (fun _ _ _ => .refl _) hD hE hF i j k).trans (h₂ i j k).symm⟩

end TongWorld.ArithmeticCuts
