import TongWorld.FastFive
import TongWorld.TriBoth

/-! # Reusing a checked triangular minor after exchanging the last two inputs -/

namespace TongWorld.ArithmeticCuts.TriCut.HexCert.Packed

theorem certified32_both {n r : ℕ} [NeZero n] {records : List Record}
    (h : records.all (check32 n r) = true)
    {m : ℕ × ℕ × ℕ} (hm : m ∈ both records) : MinorCert n r m := by
  obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hm
  have hh : MinorCert n r v.1 := certified32 h (List.mem_map.mpr ⟨v,hv,rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact hh
  · exact hh.swap

end TongWorld.ArithmeticCuts.TriCut.HexCert.Packed
