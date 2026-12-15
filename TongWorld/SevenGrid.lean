import TongWorld.SevenDetect
import TongWorld.TriThreshold

/-! # The sixth power of the error on seven labels -/

namespace TongWorld.ArithmeticCuts.TriCut

variable {p d R : ℕ} [Fact p.Prime] {δ : ℝ} {A H F : Table 7 ℤ}

/-- A twelve-row minor is excluded on each side below this threshold. -/
theorem seven_grid {C : ℝ} (hR : R ≤ 5) (hd : 0 < d) (hu : ¬ p ∣ d) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hc : Uniform 7 p C)
    (ha : CP R A) (hf : Grid d δ A H F)
    (ht : ∀ i j k, H i j k ≡ topSum 6 i j k [ZMOD (p:ℤ)]) :
    1 ≤ (d:ℝ)^R * (12*(C*δ))^6 := by
  have h := tri_threshold (A:=A) (H:=H) (F:=F) (L:=6) (by decide) (by decide) hR
    (fun hs ha hb ha' hb' ha'' hb'' => seven_detect hs ha hb ha' hb' ha'' hb'')
    hd hu hδ hC hc ha hf ht
  norm_num at h
  exact h

end TongWorld.ArithmeticCuts.TriCut
