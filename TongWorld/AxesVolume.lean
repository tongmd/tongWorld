import TongWorld.AxesField
import TongWorld.AxesReduction
import TongWorld.KoszulVolume

/-! # The full period lower bound at arbitrary fixed rank -/

namespace TongWorld.ArithmeticCuts

variable {n p d R : ℕ} [Fact p.Prime] {δ : ℝ}

/-- A lift below the volume threshold excludes the indicated choices
of slices and leading positions in this orientation. -/
private theorem axes_exclude (hn : 2*R ≤ n) (hn' : 0 < n)
    (hd : 0 < d) (hδ : 0 < δ) (u : ZMod p)
    (A H F : Fin n → Fin n → Fin n → ℤ) (a b c : Fin R → Fin n → ℝ)
    (ha : ∀ i j k, (A i j k : ℝ) = ∑ r, a r i * b r j * c r k)
    (hf : ∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k)
    (he : ∀ i j k, |(F i j k : ℝ)| ≤ (d:ℝ)*δ)
    (hlt : (d:ℝ)^R * (2*(n:ℝ)*(((p:ℝ)*n)^3*δ))^n < 1)
    (hs : ∀ i j k, u * (A i j k:ZMod p) + u * (F i j k:ZMod p) =
      if i.val+j.val+k.val=n-1 then 1 else 0) :
    ¬ AxesChoice R (u • fun i j k => (A i j k:ZMod p)) := by
  intro hc
  obtain ⟨t,_,ht,X,Y,Z,hdet⟩ :=
    axes_field hn _ (u • fun i j k => (F i j k:ZMod p)) hs hc
  exact hdet (axes_reduction hn' (Nat.sub_add_cancel (by omega : t ≤ n)) hd hδ
    A H F a b c ha hf he hlt u X Y Z)

theorem axes_volume (hr : 2 ≤ R) (hb : R + R^2 / 2 ≤ n)
    (hd : 0 < d) (hu : ¬ p ∣ d) (hδ : 0 < δ)
    (A H F : Fin n → Fin n → Fin n → ℤ) (a b c : Fin R → Fin n → ℝ)
    (ha : ∀ i j k, (A i j k : ℝ) = ∑ r, a r i * b r j * c r k)
    (hf : ∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k)
    (he : ∀ i j k, |(F i j k : ℝ)| ≤ (d:ℝ)*δ)
    (ht : ∀ i j k, H i j k ≡ topSum (n-1) i j k [ZMOD (p:ℤ)]) :
    1 ≤ (d:ℝ)^R * (2*(n:ℝ)*((p:ℝ)*n)^3*δ)^n := by
  have hn : 2*R ≤ n := by
    have h : 2*R ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hr
    omega
  have hn' : 0 < n := by omega
  rw [mul_assoc (2*(n:ℝ))]
  apply le_of_not_gt
  intro hlt
  have hlt' : (d:ℝ)^R * (2*(n:ℝ)*δ)^n < 1 := by
    have hpn : 1 ≤ (p:ℝ)*n := by
      exact_mod_cast (show 1 ≤ p*n from Nat.mul_pos (Fact.out : p.Prime).pos hn')
    have hδ' : δ ≤ ((p:ℝ)*n)^3*δ :=
      le_mul_of_one_le_left hδ.le (one_le_pow₀ hpn)
    exact lt_of_le_of_lt (by gcongr) hlt
  have ha' (i j k) : (A k i j:ℝ) = ∑ r, b r i * c r j * a r k := by
    rw [ha]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ha'' (i j k) : (A j k i:ℝ) = ∑ r, c r i * a r j * b r k := by
    rw [ha]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨ha₁,hb₁⟩ := koszul_flat (p:=p) (by omega) hd hδ A H F a b c ha hf he hlt'
  obtain ⟨ha₂,hb₂⟩ := koszul_flat (p:=p) (by omega) hd hδ
    (fun i j k => A k i j) (fun i j k => H k i j) (fun i j k => F k i j)
    b c a ha' (fun i j k => hf k i j) (fun i j k => he k i j) hlt'
  obtain ⟨ha₃,hb₃⟩ := koszul_flat (p:=p) (by omega) hd hδ
    (fun i j k => A j k i) (fun i j k => H j k i) (fun i j k => F j k i)
    c a b ha'' (fun i j k => hf j k i) (fun i j k => he j k i) hlt'
  let u := (d:ZMod p)⁻¹
  let U := u • fun i j k => (A i j k : ZMod p)
  let V := u • fun i j k => (F i j k : ZMod p)
  have hd' : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hu
  have hs (i j k) : u * (A i j k:ZMod p) + u * (F i j k:ZMod p) =
      if i.val+j.val+k.val=n-1 then 1 else 0 := by
    have ht' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (ht i j k)
    rw [← mul_add,hf,Int.cast_sub,Int.cast_mul,Int.cast_natCast,add_sub_cancel,
      inv_mul_cancel_left₀ hd',ht']
    simp [topSum]
  have hc := axes_pivots hr hn hb U V hs ((koszul_scale u _).trans ha₁)
    ((koszul_scale u _).trans ha₂) ((koszul_scale u _).trans ha₃)
    (lt_of_le_of_lt (koszul_scale u _) hb₁) (lt_of_le_of_lt (koszul_scale u _) hb₂)
    (lt_of_le_of_lt (koszul_scale u _) hb₃)
  rcases hc with hc | hc | hc
  · exact axes_exclude hn hn' hd hδ u A H F a b c ha hf he hlt hs hc
  · exact axes_exclude hn hn' hd hδ u (fun i j k => A k i j) (fun i j k => H k i j)
      (fun i j k => F k i j) b c a ha' (fun i j k => hf k i j) (fun i j k => he k i j)
      hlt (fun i j k => by rw [hs]; exact if_congr (by omega) rfl rfl) hc
  · exact axes_exclude hn hn' hd hδ u (fun i j k => A j k i) (fun i j k => H j k i)
      (fun i j k => F j k i) c a b ha'' (fun i j k => hf j k i) (fun i j k => he j k i)
      hlt (fun i j k => by rw [hs]; exact if_congr (by omega) rfl rfl) hc

end TongWorld.ArithmeticCuts
