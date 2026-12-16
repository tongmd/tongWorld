import TongWorld.OddDetect
import TongWorld.TriThreshold

/-! # Unit denominator bounds from two tests at odd prime power order -/

namespace TongWorld.ArithmeticCuts
open TriCut

/-- At odd order the rank budget puts low leading positions in all
three modes of one summand. The two tests give the required minor
whichever summand has those positions. -/
theorem odd_lower {n p e c R r s : ℕ} [NeZero n] [Fact p.Prime]
    (hn : n=p^e) (hodd : n=2*c+1) (hn3 : 3 ≤ n)
    (h : r+(s-1) ≤ n+c) (hs : 0 < s) (hrank : R ≤ r)
    (forward : LowDetect c r s (ZMod p) n)
    (backward : LowDetect c (s-1) (r+1) (ZMod p) n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^s := by
  obtain ⟨C,hC,hc⟩ := uniform_bound n p
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  apply koszul_transfer (K:=((2*s:ℕ):ℝ)*C) Fact.out hn (by positivity)
  intro d δ hd hu hδ A H F a b w ha hf he ht
  rw [mul_assoc]
  refine tri_threshold (A:=A) (H:=H) (F:=F) (by omega) hs hrank ?_
    hd hu hδ.le hC hc ⟨a,b,w,ha⟩ ⟨hf,he⟩ ht
  intro U V huv ha₁ hb₁ ha₂ hb₂ ha₃ hb₃
  rcases odd_profile huv hodd h ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ with hx|hx
  · exact .inr (forward huv hx ha₁ ha₂ ha₃)
  · exact .inl (backward huv.flip hx hb₁ hb₂ hb₃)

end TongWorld.ArithmeticCuts
