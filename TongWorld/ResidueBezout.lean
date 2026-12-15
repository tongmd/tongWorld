import TongWorld.SupportedOrder
import TongWorld.OddAction

/-! # Separating prime supports and combining annihilated sequences -/

namespace TongWorld.ArithmeticCuts

/-- Keep the entire primary part of the modulus at each prime of M. -/
theorem residue_partition {m M : ℕ} (hm : 0 < m) (hM : 0 < M) :
    ∃ g h : ℕ, m = g*h ∧ 0 < g ∧ 0 < h ∧ Nat.Coprime g h ∧ Nat.Coprime h M ∧
      (∀ p : ℕ, p.Prime → p ∣ g → p ∣ M) := by
  obtain ⟨h,he,hc⟩ := supported_order_split hm hM
  have hd : supportedOrder m M ∣ M^m := Nat.gcd_dvd_right _ _
  refine ⟨supportedOrder m M,h,he.trans (mul_comm _ _),
    Nat.gcd_pos_of_pos_left _ hm,Nat.pos_of_dvd_of_pos ⟨_,he⟩ hm,
    Nat.Coprime.of_dvd_left hd (hc.pow_right m).symm,hc,?_⟩
  exact fun _ hp hpg => hp.dvd_of_dvd_pow (hpg.trans hd)

/-- Separate the part of b supported on M from both h and the remaining part. -/
theorem residue_separate {b h M q : ℕ} (hb : 0 < b) (_hh : 0 < h) (hM : 0 < M)
    (hhM : Nat.Coprime h M) (hbq : Nat.Coprime b q) :
    ∃ a c : ℕ, b = c*a ∧ 0 < a ∧ Nat.Coprime a M ∧ Nat.Coprime c (h*a) ∧ Nat.Coprime a q := by
  obtain ⟨c,a,he,_,ha,hca,haM,hc⟩ := residue_partition hb hM
  have hch : Nat.Coprime c h :=
    Nat.coprime_of_dvd fun p hp hpc hph =>
      hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hph hhM) (hc p hp hpc)
  exact ⟨a,c,he,ha,haM,Nat.coprime_mul_iff_right.mpr ⟨hch,hca⟩,
    Nat.Coprime.of_dvd_left ⟨c,he.trans (mul_comm _ _)⟩ hbq⟩

/-- A single Bézout relation gives coefficients whose weighted spike
is exactly d*a, while each error gains the other modulus. -/
theorem residue_combine {n g h d a c : ℕ} {P Q : Polynomial ℤ} {z0 z1 : ℕ → ℤ}
    (hc : Nat.Coprime (g*d) (h*a)) (hc' : Nat.Coprime c (h*a))
    (h0 : oddAct P z0 = 0) (h1 : oddAct P z1 = 0)
    (hz0 : ∀ k, (↑(h*(c*a):ℕ):ℤ) ∣ oddAct Q ((↑(c*a:ℕ):ℤ) • cycleSpike n - z0) k)
    (hz1 : ∀ k, (↑(g*d:ℕ):ℤ) ∣ oddAct Q ((d:ℤ) • cycleSpike n - z1) k) :
    ∃ z, oddAct P z = 0 ∧ ∀ k, (↑((g*h)*(d*a):ℕ):ℤ) ∣
      oddAct Q ((↑(d*a:ℕ):ℤ) • cycleSpike n - z) k := by
  obtain ⟨u,v,huv⟩ := Nat.isCoprime_iff_coprime.mpr (Nat.coprime_mul_iff_left.mpr ⟨hc,hc'⟩)
  let r := u * (g:ℤ) * d * d
  let s := v * (h:ℤ) * a * a
  have he : r * (↑(c*a:ℕ):ℤ) + s * (d:ℤ) = (↑(d*a:ℕ):ℤ) := by
    simp only [r,s,Nat.cast_mul] at huv ⊢
    linear_combination (d:ℤ)*a * huv
  refine ⟨r • z0 + s • z1,by rw [map_add,map_smul,map_smul,h0,h1,smul_zero,smul_zero,add_zero],
    fun k => ?_⟩
  have hseq : (↑(d*a:ℕ):ℤ) • cycleSpike n - (r • z0 + s • z1) =
      r • ((↑(c*a:ℕ):ℤ) • cycleSpike n - z0) + s • ((d:ℤ) • cycleSpike n - z1) := by
    rw [smul_sub,smul_sub,smul_smul,smul_smul,sub_add_sub_comm,← add_smul,he]
  rw [hseq,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  obtain ⟨x,hx⟩ := hz0 k
  obtain ⟨y,hy⟩ := hz1 k
  rw [hx,hy]
  refine ⟨u*d*c*x + v*a*y,?_⟩
  simp only [r,s,Nat.cast_mul]
  ring

end TongWorld.ArithmeticCuts
