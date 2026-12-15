import TongWorld.KoszulCoordinates
import TongWorld.KoszulError
import TongWorld.KoszulVolume
import TongWorld.BlockFlatten

/-! # A uniform lower bound on every unit denominator at rank two -/

namespace TongWorld.ArithmeticCuts

variable {n m p t : ℕ} [NeZero n]

/-- Transfer any volume estimate on the top coefficient to the original
cyclic table. The norm loss depends only on the fixed basis change. -/
theorem koszul_transfer {R L : ℕ} {K : ℝ} (hp : p.Prime) (hn : n=p^t) (hk : 0 < K)
    (hvol : ∀ {d : ℕ} {δ : ℝ}, 0 < d → ¬ p ∣ d → 0 < δ → ∀
    (A H F : Fin n → Fin n → Fin n → ℤ) (a b c : Fin R → Fin n → ℝ),
    (∀ i j k, (A i j k : ℝ) = ∑ r, a r i * b r j * c r k) →
    (∀ i j k, F i j k = (d:ℤ)*H i j k - A i j k) →
    (∀ i j k, |(F i j k : ℝ)| ≤ (d:ℝ)*δ) →
    (∀ i j k, H i j k ≡ topSum (n-1) i j k [ZMOD (p:ℤ)]) →
    1 ≤ (d:ℝ)^R * (K*δ)^L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^L := by
  obtain ⟨X,Z,hXZ⟩ := koszul_coordinates hp hn
  obtain ⟨C,hC,hbound⟩ := koszul_error_constant X X Z
  have hnpos := NeZero.pos n
  refine ⟨K*(C*n),by positivity,?_⟩
  rintro m d ε hm hu he ⟨hd,a,b,c,A,G,E,ha,h,hE⟩
  let T := fun i j k : ZMod n => if i+j=k then (1:ℤ) else 0
  let H := fun i j k => T i j k - (m:ℤ)*G i j k
  let F := fun i j k => (d:ℤ)*H i j k - A i j k
  have hF (i j k) : |(F i j k:ℝ)| ≤ (d:ℝ) * (ε*n) := by
    have hg : (A i j k:ℝ)/d + (m:ℝ)*G i j k + E i j k = if i+j=k then 1 else 0 :=
      by rw [← ha,h]
    have hf : (F i j k:ℝ) = (d:ℝ)*E i j k := block_error_identity hd hg
    rw [hf,abs_mul,abs_of_pos (by positivity : 0 < (d:ℝ))]
    exact mul_le_mul_of_nonneg_left (by simpa using entry_bound E he.le hE i j k)
      (Nat.cast_nonneg _)
  have hHT (i j k) : H i j k ≡ T i j k [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa only [H,sub_sub_cancel] using
      (dvd_mul_of_dvd_left (show (p:ℤ) ∣ m by exact_mod_cast hm) (G i j k))
  have hA (i j k) : ∑ r, ((d:ℝ)*a r i) * b r j * c r k = (A i j k:ℝ) := by
    simp only [mul_assoc,← Finset.mul_sum]
    simp only [← mul_assoc (a _ i),ha,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  have hδ : 0 < C*n*ε := by positivity
  rw [mul_assoc K]
  refine hvol hd hu hδ (modeChange A X X Z) (modeChange H X X Z)
    (modeChange F X X Z) (fun r i => ∑ x, (X i x:ℝ)*((d:ℝ)*a r x))
    (fun r j => ∑ y, (X j y:ℝ)*b r y) (fun r k => ∑ z, (Z k z:ℝ)*c r z)
    (fun i j k => (mode_cp_factors _ _ _ hA X X Z i j k).symm)
    (koszul_mode_residual H A X X Z) ?_ ?_
  · intro i j k
    exact (hbound F _ (by positivity) hF i j k).trans_eq (by ring)
  · intro i j k
    exact (mode_change_congr hHT (A:=X) (B:=X) (C:=Z) (fun _ _ => .refl _)
      (fun _ _ => .refl _) (fun _ _ => .refl _) i j k).trans (hXZ i j k)

/-- The constant depends only on the fixed coordinate change and dimension.
Only integrality of the cleared sum is required. -/
theorem koszul_lower (hp : p.Prime) (hn : n=p^t) (hn' : 4 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m 2 d ε →
      1 ≤ (d:ℝ)^2 * (B*ε)^n := by
  letI : Fact p.Prime := ⟨hp⟩
  exact koszul_transfer (K:=2*(n:ℝ)) hp hn (by have := NeZero.pos n; positivity)
    (fun hd hu hδ => koszul_volume hn' hd hu hδ)

end TongWorld.ArithmeticCuts
