import TongWorld.KoszulFlat
import TongWorld.KoszulCorner
import TongWorld.KoszulPattern
import TongWorld.KoszulSingular
import TongWorld.ResidueModes

/-! # The volume bound for a unit at two products -/

namespace TongWorld.ArithmeticCuts
open Matrix

private theorem koszul_scale {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    (c : K) (M : Matrix I J K) : (c • M).rank ≤ M.rank := by
  classical
  have h : c • M = (c • (1 : Matrix I I K)) * M := by rw [Matrix.smul_mul,Matrix.one_mul]
  rw [h]
  exact rank_mul_le_right _ _

variable {p n d : ℕ} [Fact p.Prime] {δ : ℝ}

/-- A unit multiple of the top coefficient cannot split into two real
products on the cleared grid and an error below the indicated scale. -/
theorem koszul_volume (hn : 4 ≤ n) (hd : 0 < d) (hu : ¬ p ∣ d) (hδ : 0 < δ)
    (A H F : Fin n → Fin n → Fin n → ℤ) (a b c : Fin 2 → Fin n → ℝ)
    (ha : ∀ i j k, (A i j k : ℝ) = ∑ r, a r i * b r j * c r k)
    (hf : ∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k)
    (he : ∀ i j k, |(F i j k : ℝ)| ≤ (d:ℝ)*δ)
    (ht : ∀ i j k, H i j k ≡ topSum (n-1) i j k [ZMOD (p:ℤ)]) :
    1 ≤ (d:ℝ)^2 * (2*(n:ℝ)*δ)^n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hl : 2 ≤ l := by omega
  apply le_of_not_gt
  intro hlt
  have hz := koszul_singular hd hδ A H F a b c ha hf he hlt
  obtain ⟨ha₁,hb₁⟩ := koszul_flat (p := p) (by omega) hd hδ A H F a b c ha hf he hlt
  obtain ⟨ha₂,hb₂⟩ := koszul_flat (p := p) (by omega) hd hδ
    (fun j i => A i j) (fun j i => H i j) (fun j i => F i j) b a c
    (fun j i k => by rw [ha]; simp only [mul_comm (a _ i)]) (fun j i => hf i j)
    (fun j i => he i j) hlt
  let M := fun i j k => (A i j k : ZMod p)
  let B := fun i j k => (F i j k : ZMod p)
  have hd' : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hu
  have hsum (i j k) : M i j k + B i j k =
      (d:ZMod p) * (if i.val+j.val+k.val=l+1 then 1 else 0) := by
    have ht' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (ht i j k)
    simp only [M,B,hf,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ht',topSum,show l+2-1=l+1 by omega,
      apply_ite Int.cast,Int.cast_one,Int.cast_zero,add_sub_cancel]

  let u := (d:ZMod p)⁻¹
  have hc := koszul_corner hl (u • M) (u • B)
    (fun i j k => by
      change (d:ZMod p)⁻¹ * M i j k + (d:ZMod p)⁻¹ * B i j k = _
      rw [← mul_add,hsum,inv_mul_cancel_left₀ hd'])
    ((koszul_scale u _).trans ha₁) (lt_of_le_of_lt (koszul_scale u _) hb₁)
    ((koszul_scale u _).trans ha₂) (lt_of_le_of_lt (koszul_scale u _) hb₂)
  have hdet : (koszulTable B).det = 0 := by
    unfold B
    rw [← koszul_cast,← RingHom.map_det,hz,map_zero]
  apply koszul_pattern hl (d:ZMod p) hd' B _ hdet
  intro i j k h
  have hz' : M i j k = 0 :=
    (mul_eq_zero.mp (show u * M i j k = 0 from hc i j k h)).resolve_left (inv_ne_zero hd')
  rw [← hsum,hz',zero_add]

end TongWorld.ArithmeticCuts
