import TongWorld.OddProfile
import TongWorld.TriRows
import TongWorld.TriPattern

/-! # Detecting a minor from three low leading positions -/

namespace TongWorld.ArithmeticCuts.TriCut

/-- A low leading position in every mode and three ranks at most r
force a minor of size 2s on the other summand in some cyclic ordering. -/
def LowDetect (c r s : ℕ) (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ {A B : Table n K}, Splits A B → LowModes c A →
    (flat A).rank ≤ r → (flat (turn A)).rank ≤ r → (flat (turn (turn A))).rank ≤ r →
    Detected s B ∨ Detected s (turn B) ∨ Detected s (turn (turn B))

/-- Choose a label for each mode, then apply the certificate supplied
by the cover in the indicated cyclic ordering. -/
theorem low_detect_of_bank {c r s n : ℕ} {K : Type*} [Field K]
    {labels : List ℕ} {bank : List (ℕ × ℕ × ℕ)}
    (hc : RowsCover labels bank)
    (verified : ∀ {m}, m ∈ bank → MinorCert n s m)
    (pick : ∀ {T : Table n K}, (flat T).rank ≤ r → LowAt c T →
      ∃ x ∈ labels, Contains (orders T) x) :
    LowDetect c r s K n := by
  intro A B h hlo ha ha' ha''
  obtain ⟨m,hb,hu|hu|hu⟩ := row_dispatch hc
    (pick ha hlo.1) (pick ha' hlo.2.1) (pick ha'' hlo.2.2)
  · exact .inl (chain_detect h (verified hb) hu)
  · exact .inr (.inl (chain_detect h.turn (verified hb) hu))
  · exact .inr (.inr (chain_detect h.turn.turn (verified hb) hu))

end TongWorld.ArithmeticCuts.TriCut
