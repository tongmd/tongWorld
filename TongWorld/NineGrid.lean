import TongWorld.NineDetect
import TongWorld.TriThreshold

/-! # The eighth power of the error on nine labels -/

namespace TongWorld.ArithmeticCuts.TriCut

variable {p d R : ℕ} [Fact p.Prime] {δ : ℝ} {A H F : Table 9 ℤ}

/-- The two sides exclude minors of sizes fourteen and sixteen respectively. -/
theorem nine_grid {C : ℝ} (hR : R ≤ 6) (hd : 0 < d) (hu : ¬ p ∣ d) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hc : Uniform 9 p C)
    (ha : CP R A) (hf : Grid d δ A H F)
    (ht : ∀ i j k, H i j k ≡ topSum 8 i j k [ZMOD (p:ℤ)]) :
    1 ≤ (d:ℝ)^R * (16*(C*δ))^8 := by
  have h := tri_threshold (A:=A) (H:=H) (F:=F) (L:=8) (by decide) (by decide) hR
    (fun hs ha hb ha' hb' ha'' hb'' => nine_detect hs ha hb ha' hb' ha'' hb'')
    hd hu hδ hC hc ha hf ht
  norm_num at h
  exact h

end TongWorld.ArithmeticCuts.TriCut
