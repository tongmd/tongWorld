import TongWorld.CutIntegral

/-!
# Sharp denominator lower bound on identity cuts

Write s = N − R. The normalized Frobenius budget is s/u², with
u = x^(min R s). When R ≤ s the volume bound costs R powers of d.
When s ≤ R integral spacing gives the needed estimate directly.
-/

namespace TongWorld.ArithmeticCuts
open Matrix
open scoped Classical

private theorem cut_minor_energy {I : Type*} [Fintype I] {k : ℕ}
    (E : Matrix I I ℝ) (r c : Fin k ↪ I) :
    (∑ i, ∑ j, ((E.submatrix r c) i j)^2) ≤ ∑ i, ∑ j, (E i j)^2 := by
  have aux (e : Fin k ↪ I) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
      ∑ i, f (e i) ≤ ∑ i, f i := by
    rw [← Finset.sum_image (f := f) e.injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    aux c (fun j => (E (r i) j)^2) (fun _ => sq_nonneg _))).trans
      (aux r (fun i => ∑ j, (E i j)^2)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem cut_sharp_lower {s R m d : ℕ} {ε x : ℝ} (hs : 0 < s) (hr : 0 < R)
    (hm : 2 ≤ m) (hx : 1 ≤ x)
    (hxε : (x^(min R s))^2 * ε^2 * ((s:ℝ)+R) = s)
    (hf : CutFeasible (1 : Matrix (Fin (s+R)) (Fin (s+R)) ℝ) m R d ε) :
    x^s ≤ (d:ℝ) := by
  let u := x^(min R s)
  have hu : 1 ≤ u := one_le_pow₀ hx
  have hup : 0 < u := zero_lt_one.trans_le hu
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hscale : ε^2 * ((s:ℝ)+R) = (s:ℝ) / u^2 := by
    rw [eq_div_iff (by positivity), mul_comm, ← mul_assoc]
    exact hxε
  obtain h | h := le_total s R
  · have hi := identity_integral_lower hm hf
    rw [Fintype.card_fin, Nat.cast_add, add_sub_cancel_right, hscale] at hi
    have hd : 0 < d := hf.1
    have hsq : u^2 ≤ (d:ℝ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hi
      exact le_of_mul_le_mul_left hi (by positivity)
    simpa only [u, min_eq_right h] using le_of_sq_le_sq hsq (by positivity)
  · obtain ⟨hd,A,G,Z,E,hz,ha,he,hE⟩ := hf
    rw [identity_energy,Fintype.card_fin,Nat.cast_add,hscale] at hE
    obtain ⟨k,hk,r,c,hv⟩ := rank_residual_minor hm hd A G Z E ha hz
      (by ext i j; exact he i j)
    rw [Fintype.card_fin] at hk
    have hsk : s ≤ k := Nat.le_of_add_le_add_right hk
    have hdet : |(E.submatrix r c).det| ≤ (u⁻¹)^k := by
      have hd' := det_le_frobenius (E.submatrix r c) (inv_pos.mpr hup) (by
        rw [Fintype.card_fin,inv_pow,← div_eq_mul_inv]
        exact (cut_minor_energy E r c).trans (hE.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hsk) (sq_nonneg _))))
      rwa [Fintype.card_fin] at hd'
    have hds := hdet.trans (pow_le_pow_of_le_one (by positivity)
      ((inv_le_one₀ hup).mpr hu) hsk)
    have hpow := hv.trans (mul_le_mul_of_nonneg_left hds (by positivity))
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)] at hpow
    dsimp only [u] at hpow
    rw [min_eq_left h, ← pow_mul, Nat.mul_comm R s, pow_mul] at hpow
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hr.ne').mp hpow

end TongWorld.ArithmeticCuts
