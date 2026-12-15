import TongWorld.AxesSingular
import TongWorld.KoszulError

/-! # Lifting a variable three-slice minor with a uniform volume bound -/

namespace TongWorld.ArithmeticCuts

variable {p n l t R d : ℕ} {δ : ℝ} [NeZero p]

private def axesLift {I J : Type*} (X : J → I → ZMod p) (x : J) (i : I) : ℤ :=
  (X x i).val

private theorem axes_lift_bound {I J : Type*} (X : J → I → ZMod p) (x : J) (i : I) :
    |(axesLift X x i : ℝ)| ≤ (p:ℝ) := by
  simp only [axesLift,Int.cast_natCast,Nat.abs_cast]
  exact_mod_cast (X x i).val_lt.le

private theorem axes_mode_bound {J : Type*} (F : Fin n → Fin n → Fin n → ℤ)
    (he : ∀ i j k, |(F i j k : ℝ)| ≤ (d:ℝ)*δ)
    (X Y Z : J → Fin n → ZMod p) (x y z : J) :
    |(modeChange F (axesLift X) (axesLift Y) (axesLift Z) x y z:ℝ)| ≤
      (d:ℝ) * (((p:ℝ)*n)^3 * δ) := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, (p:ℝ)*p*p*((d:ℝ)*δ) := by
      simp only [modeChange,Int.cast_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
      simp only [Int.cast_mul,abs_mul]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul (axes_lift_bound X x i) (axes_lift_bound Y y j)
          (abs_nonneg _) (by positivity)) (axes_lift_bound Z z k) (abs_nonneg _) (by positivity))
        (he i j k) (abs_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

omit [NeZero p] in
private theorem axes_table_smul {K : Type*} [CommRing K] (u : K)
    (B : AxesModes l t → AxesModes l t → AxesModes l t → K) :
    axesTable (u • B) = u • axesTable B := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [axesTable, axesMinor]

private theorem axes_change_lift {J : Type*} (u : ZMod p)
    (F : Fin n → Fin n → Fin n → ℤ) (X Y Z : J → Fin n → ZMod p) :
    axesChange (u • fun i j k => (F i j k : ZMod p)) X Y Z =
      u • fun x y z => (modeChange F (axesLift X) (axesLift Y) (axesLift Z) x y z:ZMod p) := by
  funext x y z
  simp only [axesChange,modeChange,axesLift,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,ZMod.natCast_zmod_val,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Each field coordinate change can depend on the residual. Choosing
least nonnegative representatives costs a factor at most (pn)^3, the same
for every change and every division of the n labels into two blocks. -/
theorem axes_reduction (hn : 0 < n) (hl : l+t=n) (hd : 0 < d) (hδ : 0 < δ)
    (A H F : Fin n → Fin n → Fin n → ℤ) (a b c : Fin R → Fin n → ℝ)
    (ha : ∀ i j k, (A i j k : ℝ) = ∑ r, a r i * b r j * c r k)
    (hf : ∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k)
    (he : ∀ i j k, |(F i j k : ℝ)| ≤ (d:ℝ)*δ)
    (hlt : (d:ℝ)^R * (2*(n:ℝ)*(((p:ℝ)*n)^3*δ))^n < 1)
    (u : ZMod p) (X Y Z : AxesModes l t → Fin n → ZMod p) :
    (axesTable (axesChange (u • fun i j k => (F i j k : ZMod p)) X Y Z)).det = 0 := by
  have hp := NeZero.pos p
  let U := axesLift X
  let V := axesLift Y
  let W := axesLift Z
  have heq : F = fun i j k => (d:ℤ)*H i j k - A i j k :=
    funext fun i => funext fun j => funext fun k => hf i j k
  have hz : (axesTable (modeChange F U V W)).det = 0 := by
    refine axes_singular hn hl hd (show 0 < ((p:ℝ)*n)^3*δ by positivity)
      (modeChange A U V W) (modeChange H U V W) _
      (fun r i => ∑ x, (U i x:ℝ)*a r x) (fun r j => ∑ y, (V j y:ℝ)*b r y)
      (fun r k => ∑ z, (W k z:ℝ)*c r z)
      (fun i j k => (mode_cp_factors a b c (fun x y z => (ha x y z).symm) U V W i j k).symm)
      ?_ (axes_mode_bound F he X Y Z) hlt
    rw [heq]
    exact koszul_mode_residual H A U V W
  rw [axes_change_lift,axes_table_smul,Matrix.det_smul,← axes_cast,← RingHom.map_det,
    hz,map_zero,mul_zero]

end TongWorld.ArithmeticCuts
