import TongWorld.OddError
import TongWorld.OddGlue
import TongWorld.OddScale

/-! # Two real products from a split odd period -/

namespace TongWorld.ArithmeticCuts

open Finset

/-- A cubic and a family of quadratics give a denominator of degree
2l+3 with error bounded by a fixed constant times the inverse square
of the scale. The bound uses only the required finite window. -/
theorem odd_upper {l n m d₀ c : ℕ} [NeZero n] (a : ℤ) (b : Fin l → ℤ)
    (s y : ℕ → ℤ) (v : Fin l → ℕ → ℤ) (hm : 2 ≤ m) (hd : 0 < d₀) (hc : 3 ≤ c)
    (hs : ∀ k, seqCube (c:ℤ) s k = 0) (hy : ∀ k, seqQuad a y k = 0)
    (hv : ∀ i k, seqQuad (b i) (v i) k = 0)
    (h0 : ∀ k, (↑(m*d₀:ℕ):ℤ) ∣ (d₀:ℤ)*cycleSpike n k - s (k+1) - y k - ∑ i, v i k) :
    ∃ (C : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, d ≤ C*t^(2*l+3) ∧
      MultiFeasible (fun i j : ZMod n => i+j) m 2 d (B/(t:ℝ)^2) := by
  obtain ⟨L,hL⟩ := odd_scale hc (Nat.mul_pos (by omega : 0 < m) hd) l
  let g (k : ℕ) := |(s (k+1):ℝ)| + |(s k:ℝ)| + ∑ i, |(v i k:ℝ)|
  let M := 1 + (n:ℝ)*∑ k ∈ range (3*(n-1)+1), g k
  have hg (k : ℕ) : 0 ≤ g k := by
    unfold g
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (sum_nonneg fun _ _ => abs_nonneg _)
  have hM : 1 ≤ M := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hg i))
  refine ⟨d₀*((L+1)*(L^2+c*L+1))*L^l,M,hM,fun t ht => ?_⟩
  obtain ⟨T,D,hK,htT,hT,hcop,hD,hpair⟩ := hL t ht
  let B := (T+1)*(T^2+c*T+1)
  let W := ∏ i, D i
  let d := d₀*B*W
  let f (k : ℕ) := (W:ℤ)*(s (k+1)+(T:ℤ)*s k) +
    (B:ℤ)*∑ i, (↑(∏ j ∈ univ.erase i, D j):ℤ)*v i k
  obtain ⟨hpos,hbound⟩ := odd_denominator (c := c) D hd ht hT
    (fun i => ⟨(hD i).1,(hD i).2.1⟩)
  have hB : (B:ℤ) = ((T:ℤ)+1)*((T:ℤ)^2+(c:ℤ)*T+1) := by
    unfold B
    push_cast
    rfl
  obtain ⟨r,hr⟩ := odd_glue D c a b s y v hK hB hcop (fun i => (hD i).2.2)
    hpair hs hy hv h0
  refine ⟨d,hbound,cycle_sequence hm hpos (by decide : 0 < 2) f r hr ?_⟩
  intro k hk
  have hgk : (n:ℝ)*g k ≤ M :=
    (mul_le_mul_of_nonneg_left (single_le_sum (f := g) (fun i _ => hg i)
      (mem_range.mpr (Nat.lt_succ_of_le hk))) (Nat.cast_nonneg n)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hfk : (t:ℝ)^2 * |(f k:ℝ)| ≤ (d:ℝ)*g k :=
    odd_error (c := c) D hd htT (fun i => (hD i).1) (s (k+1)) (s k) (fun i => v i k)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = (n:ℝ)*((t:ℝ)^2 * |(f k:ℝ)|) := by ring
    _ ≤ (n:ℝ)*((d:ℝ)*g k) := mul_le_mul_of_nonneg_left hfk (Nat.cast_nonneg _)
    _ = (d:ℝ)*((n:ℝ)*g k) := mul_left_comm _ _ _
    _ ≤ (d:ℝ)*M := mul_le_mul_of_nonneg_left hgk (Nat.cast_nonneg _)

end TongWorld.ArithmeticCuts
