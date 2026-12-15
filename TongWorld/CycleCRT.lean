import TongWorld.CycleSequence

/-! # Combining equal-order recurrences with coprime moduli -/

namespace TongWorld.ArithmeticCuts

/-- Combine the two coefficient vectors with the same pair of CRT weights
at every lag. The sequence and recurrence order are unchanged. -/
theorem cycle_crt {u d R : ℕ} (hcop : Nat.Coprime u d) (F : ℕ → ℤ)
    (hu : ∃ c : Fin R → ℤ, ∀ k, F (k+R) ≡ ∑ i, c i * F (k+i.val) [ZMOD (u:ℤ)])
    (hd : ∃ c : Fin R → ℤ, ∀ k, F (k+R) ≡ ∑ i, c i * F (k+i.val) [ZMOD (d:ℤ)]) :
    ∃ c : Fin R → ℤ, ∀ k, F (k+R) ≡ ∑ i, c i * F (k+i.val) [ZMOD ((u*d:ℕ):ℤ)] := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hd
  obtain ⟨x,hx⟩ := Int.mod_coprime hcop
  obtain ⟨y,hy⟩ := Int.mod_coprime hcop.symm
  let c := fun i => (d:ℤ)*y*a i + (u:ℤ)*x*b i
  have hau (i : Fin R) : a i ≡ c i [ZMOD (u:ℤ)] := by
    have h : (u:ℤ) ∣ (u:ℤ)*x*b i := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    simpa only [c,one_mul,add_zero] using ((hy.mul_right (a i)).add h.modEq_zero_int).symm
  have hbd (i : Fin R) : b i ≡ c i [ZMOD (d:ℤ)] := by
    have h : (d:ℤ) ∣ (d:ℤ)*y*a i := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    simpa only [c,one_mul,zero_add] using (h.modEq_zero_int.add (hx.mul_right (b i))).symm
  refine ⟨c,fun k => ?_⟩
  rw [Nat.cast_mul]
  refine (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)).mp
    ⟨(ha k).trans ?_, (hb k).trans ?_⟩
  · rw [Int.modEq_iff_dvd,← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => ((hau i).mul_right _).dvd
  · rw [Int.modEq_iff_dvd,← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => ((hbd i).mul_right _).dvd

end TongWorld.ArithmeticCuts
