import TongWorld.EvenDetect
import TongWorld.TriThreshold

/-! # Denominator bounds at even prime power orders -/

namespace TongWorld.ArithmeticCuts
open TriCut

variable {n p e c R r s : ℕ} [NeZero n] [Fact p.Prime]

private theorem even_test_lower (hn : n=p^e) (hn3 : 3 ≤ n) (hs : 0 < s) (hrank : R ≤ r)
    (detect : ∀ {U V : Table n (ZMod p)}, Splits U V →
      (flat U).rank ≤ r → (flat V).rank ≤ s-1 →
      (flat (turn U)).rank ≤ r → (flat (turn V)).rank ≤ s-1 →
      (flat (turn (turn U))).rank ≤ r → (flat (turn (turn V))).rank ≤ s-1 →
      (Detected (r+1) U ∨ Detected (r+1) (turn U) ∨ Detected (r+1) (turn (turn U))) ∨
      (Detected s V ∨ Detected s (turn V) ∨ Detected s (turn (turn V)))) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^s := by
  obtain ⟨C,hC,hc⟩ := uniform_bound n p
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  apply koszul_transfer (K:=((2*s:ℕ):ℝ)*C) Fact.out hn (by positivity)
  intro d δ hd hu hδ A H F a b w ha hf he ht
  rw [mul_assoc]
  exact tri_threshold (A:=A) (H:=H) (F:=F) (by omega) hs hrank detect
    hd hu hδ.le hC hc ⟨a,b,w,ha⟩ ⟨hf,he⟩ ht

/-- With an extra dimension in the two kernels the ordinary tests
strictly below the midpoint suffice. -/
theorem even_strict_lower (hn : n=p^e) (heven : n=2*c) (hn3 : 3 ≤ n)
    (h : r+(s-1) < n+c) (hs : 0 < s) (hrank : R ≤ r)
    (forward : LowDetect (c-1) r s (ZMod p) n)
    (backward : LowDetect (c-1) (s-1) (r+1) (ZMod p) n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^s := by
  apply even_test_lower hn hn3 hs hrank
  intro U V huv ha₁ hb₁ ha₂ hb₂ ha₃ hb₃
  rcases even_strict_profile huv heven h ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ with hx|hx
  · exact .inr (forward huv hx ha₁ ha₂ ha₃)
  · exact .inl (backward huv.flip hx hb₁ hb₂ hb₃)

/-- At the critical dimension allow the midpoint in each ordinary
test and check the upper half on both sides. -/
theorem even_lower (hn : n=p^e) (heven : n=2*c) (hn3 : 3 ≤ n)
    (h : r+(s-1) ≤ n+c) (hs : 0 < s) (hrank : R ≤ r)
    (forward : LowDetect c r s (ZMod p) n)
    (backward : LowDetect c (s-1) (r+1) (ZMod p) n)
    (highForward : HighDetect c r s (ZMod p) n)
    (highBackward : HighDetect c (s-1) (r+1) (ZMod p) n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^s := by
  apply even_test_lower hn hn3 hs hrank
  intro U V huv ha₁ hb₁ ha₂ hb₂ ha₃ hb₃
  rcases even_profile huv heven h ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ with hx|hx|hx|hx
  · exact .inr (forward huv hx ha₁ ha₂ ha₃)
  · exact .inl (backward huv.flip hx hb₁ hb₂ hb₃)
  · exact .inr (highForward huv hx ha₁ ha₂ ha₃)
  · exact .inl (highBackward huv.flip hx hb₁ hb₂ hb₃)

end TongWorld.ArithmeticCuts
