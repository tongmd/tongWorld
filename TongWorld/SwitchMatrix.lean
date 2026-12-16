import TongWorld.SwitchExclude
import TongWorld.SwitchLate
import TongWorld.SwitchLift

/-! # From a checked priority rule to a cyclic rank witness -/

namespace TongWorld.ArithmeticCuts.Pencil.Duo
open TriCut Module

variable {n t m q u d x y z s : ℕ} {X Y Z : Fin n → Prop} {p : Ladder}

private theorem later_switch {src : List ℕ}
    (hn : n = t+m) (ht : t = d+u) (ey : Encoded m q y) (ez : Encoded m q z)
    (mx : Marks X t x) (my : Marks Y t y) (mz : Marks Z t z)
    (hy : level p y ≤ 2) (hz : level p z ≤ 2)
    (hm : x ∈ src) (hc : LaterChecked p src s m u q) (hs : s < m) :
    Switch X Y Z d := by
  rcases hc with rfl | ⟨hu,hbit,hc⟩
  · simp at hm
  have go {S : Fin n → Prop} {v : ℕ} (he : Encoded m q v) (hl : level p v ≤ 2)
      (hS : Marks S t v) : HighOptions X S (t+s) (u+s) := by
    obtain ⟨full,b,w,hw,hb,hf⟩ := walk_ok he hc
    unfold lateCheck at hw
    split at hw
    · simp only [Bool.and_eq_true,beq_iff_eq] at hw
      rw [hf hw.1] at hw
      omega
    exact rescue_ok hn hu mx (fun j i hj hi => hS j i hj (hb i hi)) hm hw
  refine ⟨⟨t+s,by omega⟩,mx _ _ rfl (List.all_eq_true.mp hbit x hm),?_⟩
  change HighOptions X Y (t+s) (t+s-d) ∧ HighOptions X Z (t+s) (t+s-d)
  rw [show t+s-d=u+s by omega]
  exact ⟨go ey hy my,go ez hz mz⟩

theorem verified_choice (hc : Verified m q u p) (hu : u ≤ m) (hm : 2 < m) :
    Swappable m q u := by
  refine choose_level (level p) ?_ ?_
  · intro a h
    simp only [level,h,if_true]
    split_ifs <;> decide
  intro n t d X Y Z hn ht x y z ex ey ez hp hy hz mx my mz
  by_cases h₀ : x.testBit 0 = true
  · refine ⟨⟨t,by omega⟩,mx _ 0 (by simp) h₀,?_⟩
    change HighOptions X Y t (t-d) ∧ HighOptions X Z t (t-d)
    rw [show t-d = u by omega]
    exact ⟨plain_options hn hu ex ey h₀ mx my hy hc.plain,
      plain_options hn hu ex ez h₀ mx mz hz hc.plain⟩
  have hb : x.testBit 0 = false := Bool.eq_false_iff.mpr h₀
  simp [level,hb] at hp
  have h₂ : level p x ≤ 2 := by
    simp only [level,hb,Bool.false_eq_true,if_false]
    split <;> decide
  by_cases hmem : x ∈ p.later ∨ x ∈ p.last
  · rcases hmem with ha|hb
    · exact later_switch hn ht ey ez mx my mz (hy.trans h₂) (hz.trans h₂) ha hc.first (by omega)
    · exact later_switch hn ht ey ez mx my mz (hy.trans h₂) (hz.trans h₂) hb hc.second hm
  · simp [hmem] at hp

theorem choose_three {K : Type*} [Field K] {A B C : Submodule K (V n K)} {R : ℕ}
    (hn : n=t+m) (hq : R=t+q) (hh : t=d+u) (hk : R<n)
    (hx : n-R ≤ finrank K A) (hy : n-R ≤ finrank K B) (hz : n-R ≤ finrank K C)
    (ha : A ≤ tail n K t) (hb : B ≤ tail n K t) (hc : C ≤ tail n K t)
    (ht : ∃ i : Fin n, i.val = t ∧ Pivot A i) (hw : Swappable m q u) :
    Switch (Pivot A) (Pivot B) (Pivot C) d ∨
    Switch (Pivot B) (Pivot C) (Pivot A) d ∨
    Switch (Pivot C) (Pivot A) (Pivot B) d := by
  obtain ⟨x,ex,mx,hx⟩ := encode_tail hn hq hk hx ha
  obtain ⟨y,ey,my,_⟩ := encode_tail hn hq hk hy hb
  obtain ⟨z,ez,mz,_⟩ := encode_tail hn hq hk hz hc
  exact hw hn hh x y z ex ey ez (hx ht) mx my mz

theorem rotated_eleven {R : ℕ} {K : Type*} [Field K] (hn : n=R+12) (hr : R=d+11)
    (hw₇ : Swappable 19 7 4) (hw₈ : Swappable 20 8 3) (hw₉ : Swappable 21 9 2) :
    Rotating n R d K := by
  intro t X Y Z ht hu hq hx hy hz ha hb hc h
  have hle : R-t ≤ 9 := by omega
  rcases (show R-t = 7 ∨ R-t = 8 ∨ R-t = 9 by omega) with e|e|e
  · exact choose_three (by omega) (by omega) (by omega) (by omega) hx hy hz ha hb hc h hw₇
  · exact choose_three (by omega) (by omega) (by omega) (by omega) hx hy hz ha hb hc h hw₈
  · exact choose_three (by omega) (by omega) (by omega) (by omega) hx hy hz ha hb hc h hw₉

end TongWorld.ArithmeticCuts.Pencil.Duo
