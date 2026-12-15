import TongWorld.SupportedClasses

/-! # Avoiding all primes of an arbitrary period -/

namespace TongWorld.ArithmeticCuts

/-- Keeping the full powers of the common primes does not change
which periods are coprime to the result. -/
theorem supported_coprime_iff {N m L : ℕ} (hn : 0 < N) :
    Nat.Coprime (supportedOrder N m) L ↔ Nat.Coprime (Nat.gcd N m) L := by
  constructor
  · have hdiv : Nat.gcd N m ∣ supportedOrder N m :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (dvd_pow_self m hn.ne'))
    exact Nat.Coprime.of_dvd_left hdiv
  intro h
  by_contra hbad
  obtain ⟨p,hp,hpS,hpL⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hpN := hpS.trans (Nat.gcd_dvd_left N (m^N))
  have hpm := hp.dvd_of_dvd_pow (hpS.trans (Nat.gcd_dvd_right N (m^N)))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Nat.dvd_gcd hpN hpm,hpL⟩) h

variable {I H : Type*} [Fintype I] [DecidableEq I] [Group H] [MulAction H I]
    {m L : ℕ} (o : I) (D : I → I → I)
    (ht : Function.Surjective (fun g : H => g • o)) (hD : RecordMerge.Exact H o D)

include ht hD in
/-- A family attaining the unrestricted exponent can avoid every prime
of a fixed period exactly when no prime divides the order, modulus and period. -/
theorem record_supported_avoidance_iff (hn : 2 ≤ Fintype.card I) (hm : 2 ≤ m) (hL : 0 < L) :
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, MergeFeasible D m d ε ∧ Nat.Coprime d L ∧
        (d:ℝ)*ε^(Fintype.card I-1) ≤ C) ↔ Nat.Coprime (Nat.gcd (Fintype.card I) m) L := by
  constructor
  · rintro ⟨C,hC,h⟩
    rw [Nat.Coprime,Nat.gcd_assoc]
    apply (record_avoidance_iff o D ht hD hn hm (Nat.gcd_dvd_left m L)).mp
    refine ⟨C,hC,fun ε he hu => ?_⟩
    obtain ⟨d,hf,hc,hb⟩ := h ε he hu
    exact ⟨d,hf,Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) hc,hb⟩
  intro hr
  have hc := (supported_coprime_iff (show 0 < Fintype.card I by omega)).mpr hr
  obtain ⟨C,hC,h⟩ := record_supported_witness o ht hD hm hL
  refine ⟨C,hC,fun ε he hu => ?_⟩
  obtain ⟨d,hf,hg,hb⟩ := h ε he hu
  exact ⟨d,hf,hg.trans hc.gcd_eq_one,hb⟩

end TongWorld.ArithmeticCuts
