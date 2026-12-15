import TongWorld.ResidueMaps
import TongWorld.ResidueDigit
import TongWorld.ResidueBinomial

/-! # A fixed integer error numerator at rank n−1 for odd prime-power order -/

namespace TongWorld.ArithmeticCuts

private theorem odd_mode_split {I J : Type*} [Fintype I] (r : ℤ) (H U V : I → I → I → ℤ)
    (he : ∀ i j k, r * H i j k = r * U i j k + V i j k)
    (X Y Z : J → I → ℤ) (x y z : J) :
    r * modeChange H X Y Z x y z = r * modeChange U X Y Z x y z + modeChange V X Y Z x y z := by
  simp only [modeChange,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm r,he,mul_add,mul_left_comm r]

private theorem odd_mode_double {I J : Type*} [Fintype I] (T : I → I → I → ℤ)
    (X Y Z : J → I → ℤ) (x y z : J) :
    modeChange T (fun a i => 2 * X a i) Y Z x y z = 2 * modeChange T X Y Z x y z := by
  simp only [modeChange,Finset.mul_sum,mul_assoc]

/-- The two pieces of the top coefficient use the same tensor with
different integral maps. Since −2r = 1−n ≡ 1 modulo p, the second piece gives a
fixed error numerator for every denominator in the progression. -/
theorem residue_power_lift {p t n : ℕ} [NeZero n] (hp : p.Prime) (ho : 2 < p)
    (ht : 0 < t) (hn : n = p^t) :
    ∃ F : ZMod n → ZMod n → ZMod n → ℤ, ∀ d : ℕ, 0 < d → d ≡ 1 [MOD p] →
      ResidueCP (p*d) (n-1) (fun i j k => (d:ℤ)*(if i+j=k then 1 else 0) - F i j k) := by
  have hdv : p ∣ n := by rw [hn]; exact dvd_pow (dvd_refl _) ht.ne'
  have hl := Nat.le_of_dvd (NeZero.pos n) hdv
  have hodd : Odd n := by rw [hn]; exact (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨r,hr⟩ := hodd
  have hr' : 0 < r := by omega
  obtain ⟨I,inst,T,A,B,hT,hs⟩ := residue_digit hr' hr
  obtain ⟨X,Y,Z,hx⟩ := residue_power_binomial hp ht hn
  let V := modeChange T B B B
  refine ⟨fun i j k => -2 * modeChange V X Y Z i j k,fun d hd hdp => ?_⟩
  have hc : Nat.Coprime p d :=
    (Nat.coprime_of_mul_modEq_one 1 (by simpa using hdp : d * 1 ≡ 1 [MOD p])).symm
  have htensor : ResidueCP (p*d) (n-1) T := by
    rw [show n-1 = 2*r by omega]
    exact hT _ (Nat.mul_pos hp.pos hd)
  refine residue_cp_modes_crt hc htensor (fun i u => ∑ j, X i j * A j u)
    (fun i u => ∑ j, Y i j * A j u) (fun i u => ∑ j, Z i j * A j u)
    (fun i u => ∑ j, (2 * X i j) * B j u) (fun i u => ∑ j, Y i j * B j u)
    (fun i u => ∑ j, Z i j * B j u) _ ?_ ?_
  · intro i j k
    rw [← mode_change_comp T A A A X Y Z]
    have hd' : (d:ℤ) ≡ 1 [ZMOD (p:ℤ)] := by simpa using Int.natCast_modEq_iff.mpr hdp
    have h := hd'.mul (hx i j k).symm
    rw [one_mul] at h
    refine (h.sub (Int.ModEq.refl _)).trans ?_
    have he := odd_mode_split (r:ℤ) _ _ _ hs X Y Z i j k
    rw [Int.modEq_iff_dvd]
    apply dvd_trans (Int.natCast_dvd_natCast.mpr hdv)
    refine ⟨modeChange (modeChange T A A A) X Y Z i j k -
      modeChange (topSum (n-1)) X Y Z i j k,?_⟩
    have hn' : (n:ℤ) = 2*(r:ℤ)+1 := by omega
    rw [hn']
    unfold V
    linear_combination 2 * he
  · intro i j k
    rw [← mode_change_comp T B B B (fun x j => 2 * X x j) Y Z,odd_mode_double,
      Int.modEq_iff_dvd]
    refine ⟨-(if i+j=k then 1 else 0),?_⟩
    unfold V
    ring

/-- The prime case is the first power. -/
theorem residue_odd_lift {p : ℕ} [NeZero p] (hp : p.Prime) (ho : 2 < p) :
    ∃ F : ZMod p → ZMod p → ZMod p → ℤ, ∀ d : ℕ, 0 < d → d ≡ 1 [MOD p] →
      ResidueCP (p*d) (p-1) (fun i j k => (d:ℤ)*(if i+j=k then 1 else 0) - F i j k) :=
  residue_power_lift hp ho Nat.one_pos (pow_one p).symm

end TongWorld.ArithmeticCuts
