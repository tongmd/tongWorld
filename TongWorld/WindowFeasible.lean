import TongWorld.WindowError
import TongWorld.CycleCRT

/-! # A single rank budget for the two parts of the denominator -/

namespace TongWorld.ArithmeticCuts
open Polynomial

variable {n m L R D d t u : ℕ} [NeZero n]

omit [NeZero n] in
private theorem window_crt (hc : Nat.Coprime (m*d) D)
    (Q A : ℤ[X]) (hQ : Q.Monic) (hq : Q.natDegree = R)
    (hA : A.Monic) (ha : A.natDegree = R)
    (z v : ℕ → ℤ) (hz : ∀ k, (↑(m*d:ℕ):ℤ) ∣ oddAct Q ((d:ℤ) • cycleSpike n - z) k)
    (hv : ∀ k, (D:ℤ) ∣ oddAct A v k) :
    ∃ c : Fin R → ℤ,
      let f := fun k => (D:ℤ)*z k - (↑(m*d:ℕ):ℤ)*v k
      let F := fun k => (↑(d*D:ℕ):ℤ)*cycleSpike n k - f k
      ∀ k, F (k+R) ≡ ∑ i, c i * F (k+i.val) [ZMOD ((m*(d*D):ℕ):ℤ)] := by
  let F := (D:ℤ) • ((d:ℤ) • cycleSpike n - z) + (↑(m*d:ℕ):ℤ) • v
  have h₁ (k) : (↑(m*d:ℕ):ℤ) ∣ oddAct Q F k := by
    simp only [F,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_right (hz k) _) (dvd_mul_right _ _)
  have h₂ (k) : (D:ℤ) ∣ oddAct A F k := by
    simp only [F,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (hv k) _)
  obtain ⟨c,h⟩ := cycle_crt hc F (window_recur hQ hq _ h₁) (window_recur hA ha _ h₂)
  have he : (fun k => (↑(d*D:ℕ):ℤ)*cycleSpike n k -
      ((D:ℤ)*z k - (↑(m*d:ℕ):ℤ)*v k)) = F := by
    funext k
    simp only [F,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_mul]
    ring
  refine ⟨c,?_⟩
  rw [← he,Nat.mul_assoc] at h
  exact h

/-- Only a fixed finite segment of z enters the tolerance. -/
noncomputable def windowCost (n L K : ℕ) (z : ℕ → ℤ) : ℝ :=
  1+(n:ℝ)*K*∑ k ∈ Finset.range (3*(n-1)+1), (windowMass L z k : ℝ)

theorem window_cost_pos (n L K : ℕ) (z : ℕ → ℤ) : 1 ≤ windowCost n L K z :=
  le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ => Int.cast_nonneg.mpr (window_mass_nonneg L z k)))

theorem window_feasible (hm : 2 ≤ m) (hd : 0 < d) (hD : 0 < D)
    (hc : Nat.Coprime (m*d) D) (hr : 0 < R) (hR : R ≤ L)
    (ht : 1 ≤ t) (hu : t ≤ u) (he : D = u^L)
    (Q A : ℤ[X]) (hQ : Q.Monic) (hq : Q.natDegree = R)
    (hA : A.Monic) (ha : A.natDegree = R)
    (z v : ℕ → ℤ) (hz : ∀ k, (↑(m*d:ℕ):ℤ) ∣ oddAct Q ((d:ℤ) • cycleSpike n - z) k)
    (hv : ∀ k, (D:ℤ) ∣ oddAct A v k)
    (hb : ∀ k, |(D:ℤ)*z k - (↑(m*d:ℕ):ℤ)*v k| ≤
      (↑(m*d:ℕ):ℤ)*↑(u^(L-R):ℕ)*windowMass L z k) :
    MultiFeasible (fun i j : ZMod n => i+j) m R (d*D) (windowCost n L (m*d) z/(t:ℝ)^R) := by
  obtain ⟨c,hc'⟩ := window_crt hc Q A hQ hq hA ha z v hz hv
  let K := m*d
  let f := fun k => (D:ℤ)*z k - (K:ℤ)*v k
  refine cycle_sequence hm (Nat.mul_pos hd hD) hr f c hc' ?_
  intro k hk
  have hm' (i) : 0 ≤ (windowMass L z i:ℝ) :=
    Int.cast_nonneg.mpr (window_mass_nonneg _ _ _)
  have hb' : (n:ℝ)*K*(windowMass L z k:ℝ) ≤ windowCost n L K z := by
    have hsum := Finset.single_le_sum (f := fun i => (windowMass L z i:ℝ))
      (fun i _ => hm' i)
      (show k ∈ Finset.range (3*(n-1)+1) from Finset.mem_range.mpr (by omega))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
      (le_add_of_nonneg_left zero_le_one)
  have he' : (u:ℝ)^(L-R)*t^R ≤ ↑(d*D:ℕ) := by
    have h : u^(L-R)*t^R ≤ d*D := by
      calc
        _ ≤ u^(L-R)*u^R := by gcongr
        _ = D := by rw [← pow_add,Nat.sub_add_cancel hR,he]
        _ ≤ d*D := Nat.le_mul_of_pos_left _ hd
    exact_mod_cast h
  have hf : |(f k:ℝ)| ≤ (K:ℝ)*u^(L-R)*(windowMass L z k:ℝ) := by
    exact_mod_cast (show |f k| ≤ (K:ℤ)*↑(u^(L-R):ℕ)*windowMass L z k from hb k)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (n:ℝ)*((K:ℝ)*u^(L-R)*(windowMass L z k:ℝ))*t^R := by gcongr
    _ = ((u:ℝ)^(L-R)*t^R)*((n:ℝ)*K*(windowMass L z k:ℝ)) := by ring
    _ ≤ _ := mul_le_mul he' hb' (mul_nonneg (by positivity) (hm' k)) (by positivity)

end TongWorld.ArithmeticCuts
