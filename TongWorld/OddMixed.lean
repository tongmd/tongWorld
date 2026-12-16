import TongWorld.MixedLower
import TongWorld.MixedCertify
import TongWorld.FastFiveBoth
import TongWorld.LowMasks

/-! # Combining the two kinds of three-slice tests at odd order -/

namespace TongWorld.ArithmeticCuts.TriCut
open HexCert

def LowEither (c r s : ℕ) (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ {A B : Table n K}, Splits A B → LowModes c A →
    (flat A).rank ≤ r → (flat (turn A)).rank ≤ r → (flat (turn (turn A))).rank ≤ r →
    EitherDetected s B ∨ EitherDetected s (turn B) ∨ EitherDetected s (turn (turn B))

theorem combined_low {c n k r s : ℕ} [NeZero n] {K : Type*} [Field K]
    {labels : List ℕ} {ordinary mixed : List Record}
    (hc : RowsCover labels (both ordinary ++ both mixed))
    (ho : ordinary.all (Packed.check32 n s) = true) (hm : mixed.all (Mixed.check32 n s) = true)
    (pick : MaskArray.Covers n k c labels) (hr : r+k ≤ n) : LowEither c r s K n := by
  have check {A B : Table n K} {m : ℕ × ℕ × ℕ} (h : Splits A B)
      (hb : m ∈ both ordinary ++ both mixed)
      (hu : Uses m (orders A) (orders (turn A)) (orders (turn (turn A)))) :
      EitherDetected s B := by
    rcases List.mem_append.mp hb with hx|hx
    · exact .inl (chain_detect h (Packed.certified32_both ho hx) hu).poly
    exact .inr (mixed_detect h (Mixed.certified32_both hm hx) hu)
  intro A B h hl ha ha' ha''
  obtain ⟨m,hb,hu|hu|hu⟩ := row_dispatch hc (MaskArray.select pick hr ha hl.1)
    (MaskArray.select pick hr ha' hl.2.1) (MaskArray.select pick hr ha'' hl.2.2)
  · exact .inl (check h hb hu)
  · exact .inr (.inl (check h.turn hb hu))
  · exact .inr (.inr (check h.turn.turn hb hu))

theorem odd_mixed_lower {n p e c R r s : ℕ} [NeZero n] [Fact p.Prime]
    (hn : n=p^e) (hodd : n=2*c+1) (h : r+(s-1) ≤ n+c) (hs : 0 < s) (hrank : R ≤ r)
    (forward : LowEither c r s (ZMod p) n) (backward : LowEither c (s-1) (r+1) (ZMod p) n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m d : ℕ} {ε : ℝ}, p ∣ m → ¬ p ∣ d → 0 < ε →
      MultiFeasible (fun i j : ZMod n => i+j) m R d ε →
      1 ≤ (d:ℝ)^R * (B*ε)^s := by
  refine mixed_lower hn hs hrank ?_
  intro A B hab ha hb ha' hb' ha'' hb''
  rcases odd_profile hab hodd h ha hb ha' hb' ha'' hb'' with hx|hx
  · exact .inr (forward hab hx ha ha' ha'')
  · exact .inl (backward hab.flip hx hb hb' hb'')

end TongWorld.ArithmeticCuts.TriCut
