import TongWorld.NineteenOrders

/-! # Restricting the choices when the first pivot exceeds ten -/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen

def Q415.late : List ℕ := [
  30720,47104,55296,59392,61440,79872,88064,92160,94208,104448,108544,110592,
  116736,118784,122880,145408,153600,157696,159744,169984,174080,176128,182272,184320,
  188416,202752,206848,208896,215040,217088,221184,231424,233472,237568,245760,276480,
  284672,288768,290816,301056,305152,307200,313344,315392,319488,333824,337920,339968,
  346112,348160,352256,362496,364544,368640,376832,399360,403456,405504,411648,413696,
  417792,428032,430080,434176,442368,460800,462848,466944,475136,491520]

def Q516.late : List ℕ := [
  63488,96256,112640,120832,124928,126976,161792,178176,186368,190464,192512,210944,
  219136,223232,225280,235520,239616,241664,247808,249856,253952,292864,309248,317440,
  321536,323584,342016,350208,354304,356352,366592,370688,372736,378880,380928,385024,
  407552,415744,419840,421888,432128,436224,438272,444416,446464,450560,464896,468992,
  471040,477184,479232,483328,493568,495616,499712,507904]

variable {K : Type*} [Field K] {A : Table 19 K}

private theorem late_pick {high late : List ℕ}
    (he : late = high.filter (fun x => !(x.testBit 9 || x.testBit 10)))
    (h : Picks A high) (hl : ¬ LowAt 10 A) : Picks A late := by
  obtain ⟨x,hx,hp⟩ := h
  have h9 : x.testBit 9 = false :=
    Bool.eq_false_iff.mpr fun ht => hl ⟨9,by decide,hp 9 ht⟩
  have h10 : x.testBit 10 = false :=
    Bool.eq_false_iff.mpr fun ht => hl ⟨10,by decide,hp 10 ht⟩
  rw [he]
  exact ⟨x,List.mem_filter.mpr ⟨hx,by simp [h9,h10]⟩,hp⟩

theorem late_pick_four (h : Picks A Q415.high) (hl : ¬ LowAt 10 A) : Picks A Q415.late :=
  late_pick (by decide +kernel) h hl

theorem late_pick_five (h : Picks A Q516.high) (hl : ¬ LowAt 10 A) : Picks A Q516.late :=
  late_pick (by decide +kernel) h hl

end TongWorld.ArithmeticCuts.TriCut.Nineteen
