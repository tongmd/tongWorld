import TongWorld.BinaryFirstRoot

/-! # Counting binary misses on geometric intervals -/

namespace TongWorld.ArithmeticCuts

open scoped Classical

/-- The number of integer reciprocal scales in `(K,N]` where the first root fails. -/
noncomputable def binaryMissCount (m K N : ℕ) : ℕ :=
  ((Finset.Ioc K N).filter (binaryMiss m)).card

/-- A hit in each geometric interval and a relative spacing bound give
two-sided linear bounds in the number of intervals. -/
theorem binary_miss_count {m K C : ℕ} (hK : 0 < K) (hC : 2 ≤ C)
    (hl : ∀ k : ℕ, K ≤ k → ∃ n : ℕ, k < n ∧ n ≤ C*k ∧ binaryMiss m n)
    (hu : ∀ n k : ℕ, K ≤ n → n < k → binaryMiss m n → binaryMiss m k →
      n < 8*m^2*(k-n)) (t : ℕ) :
    t ≤ binaryMissCount m K (K*C^t) ∧ binaryMissCount m K (K*C^t) ≤ (8*m^2*C)*t := by
  let A := 8*m^2
  have hA : 0 < A := by
    obtain ⟨n,hn,_,hnm⟩ := hl K le_rfl
    obtain ⟨k,hk,_,hkm⟩ := hl n hn.le
    exact Nat.pos_of_mul_pos_right ((hK.trans hn).trans (hu n k hn.le hk hnm hkm))
  induction t with
  | zero => simp [binaryMissCount]
  | succ t ih =>
    let J := K*C^t
    have hJ : K ≤ J := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hp := hK.trans_le hJ
    have hjc : J ≤ C*J := Nat.le_mul_of_pos_left _ (by omega)
    have hsplit : binaryMissCount m K (K*C^(t+1)) =
        binaryMissCount m K J + binaryMissCount m J (C*J) := by
      have hmul : K*C^(t+1) = C*J := by unfold J; ring
      unfold binaryMissCount
      rw [hmul, ← Finset.Ioc_union_Ioc_eq_Ioc hJ hjc, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
          (Finset.Ioc_disjoint_Ioc_of_le le_rfl))]
    have hlow : 0 < binaryMissCount m J (C*J) := by
      obtain ⟨n,hn,hn',hm⟩ := hl J hJ
      exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn,hn'⟩,hm⟩⟩
    have hupp : binaryMissCount m J (C*J) ≤ A*C := by
      let S := (Finset.Ioc J (C*J)).filter (binaryMiss m)
      have hmap : ∀ n ∈ S, A*n/J ∈ Finset.Ioc 0 (A*C) := by
        intro n hn
        obtain ⟨hn₁,hn₂⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        refine Finset.mem_Ioc.mpr ⟨Nat.div_pos
          (hn₁.le.trans (Nat.le_mul_of_pos_left n hA)) hp, ?_⟩
        calc
          _ ≤ A*(C*J)/J := Nat.div_le_div_right (Nat.mul_le_mul_left A hn₂)
          _ = _ := by rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hp]
      have hmono : StrictMonoOn (fun n : ℕ => A*n/J) (S : Set ℕ) := by
        intro n hn k hk hnk
        obtain ⟨hn',hnm⟩ := Finset.mem_filter.mp hn
        have hjn := (Finset.mem_Ioc.mp hn').1
        have hgap : J < A*(k-n) :=
          hjn.trans (hu n k (hJ.trans hjn.le) hnk hnm (Finset.mem_filter.mp hk).2)
        rw [Nat.mul_sub] at hgap
        change A*n/J < A*k/J
        apply (Nat.le_div_iff_mul_le hp).mpr
        rw [Nat.succ_mul]
        have := Nat.div_mul_le_self (A*n) J
        omega
      have hcard := Finset.card_le_card_of_injOn (fun n => A*n/J) hmap hmono.injOn
      rw [Nat.card_Ioc, Nat.sub_zero] at hcard
      exact hcard
    rw [hsplit, Nat.mul_succ]
    exact ⟨Nat.add_le_add ih.1 hlow, Nat.add_le_add ih.2 hupp⟩

end TongWorld.ArithmeticCuts
