import TongWorld.DuoGraph
import TongWorld.DuoScan
import TongWorld.DuoWindows

/-! # Counting the absent displacements

A failed one-shift test removes one displacement. A successful pair in a
failed search also loses a displacement. The matching uses fresh positions
at every step, so each packet consumes one unit of codimension.
-/

namespace TongWorld.ArithmeticCuts.Pencil.Duo
open Finset TriCut Module
variable {m u q y z w i l n R t v : ℕ} {tie : Bool} {K : Type*} [Field K]

private theorem fresh_count (M : Finset ℕ)
    (hs : ∀ a, 0 < a → a < m → alone m u y a tie = true → a ∈ M)
    (hp : ∀ a b c r, 0 < a → a < b → b < m → paired m u y a b c r = true →
      a ∈ M ∨ b ∈ M)
    (h : matching m u y tie q z w = true)
    (D : Finset ℕ) (hd : ∀ a ∈ M, z.testBit a = false → a ∈ D) : q ≤ D.card := by
  induction q generalizing z w D with
  | zero => exact Nat.zero_le _
  | succ q ih =>
    have step {z' w' a : ℕ} (hn : a ∈ M) (ha : z.testBit a = false)
        (hadd : z'.testBit a = true) (hsub : ∀ x, z'.testBit x = false → z.testBit x = false)
        (hrest : matching m u y tie q z' w' = true) : q+1 ≤ D.card := by
      have had := hd a hn ha
      have hq := ih hrest (D.erase a) (fun x hx hb => mem_erase.mpr
        ⟨by rintro rfl; simp [hadd] at hb,hd x hx (hsub x hb)⟩)
      rw [card_erase_of_mem had] at hq
      have : 0 < D.card := card_pos.mpr ⟨a,had⟩
      omega
    rw [matching] at h
    split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true',decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨ha,hab⟩,hb⟩,hta⟩,htb⟩,hok⟩,hrest⟩ := h
      rcases hp _ _ _ _ ha hab hb hok with hx|hx
      · exact step hx hta (by simp [Nat.testBit_two_pow])
          (by intro x; simp; tauto) hrest
      · exact step hx htb (by simp [Nat.testBit_two_pow])
          (by intro x; simp; tauto) hrest
    · rename_i hn
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
      obtain ⟨⟨⟨ha,hta⟩,hok⟩,hrest⟩ := h
      exact step (hs _ (Nat.pos_of_ne_zero hn) ha hok) hta
        (by simp [Nat.testBit_two_pow]) (by intro x; simp; tauto) hrest

private theorem omissions {S : Submodule K (V n K)} (ht : t ≤ R) (hr : R ≤ n)
    (hs : n-R ≤ finrank K S) (hs' : S ≤ tail n K t) (hl : t ≤ l) :
    ((topMissing S (n-l)).image (fun i => i.val-l)).card ≤ R-t := by
  have sub : topMissing S (n-l) ⊆ topMissing S (n-t) := by
    intro j hj
    obtain ⟨hv,hp⟩ := mem_topMissing.mp hj
    exact mem_topMissing.mpr ⟨by omega,hp⟩
  exact card_image_le.trans ((card_le_card sub).trans
    (by have := topMissing_rank (ht.trans hr) hs'; omega))

/-- Use a suffix of the target and the first m−1 positive shifts of the
source. Only a window filling the entire interval may invoke the tie rule. -/
theorem window_options {X S : Submodule K (V n K)}
    (ht : t ≤ R) (hx : n-R ≤ finrank K X) (hs : n-R ≤ finrank K S)
    (hx' : X ≤ tail n K t) (hs' : S ≤ tail n K t) (htie : PreferMissing X S t)
    (hw : Window m u q tie) (hm : 0 < m) (hmu : u ≤ m) (hu : v ≤ u)
    (hq : R-t ≤ q) (hl : t+m ≤ n) (hr : R < n) (he : tie = true → t+m=n) :
    Options (Pivot X) (Pivot S) t v := by
  let l := n-m
  have hn : n = l+m := by omega
  let L := (topMissing S (n-l)).image (fun i => i.val-l)
  have hL : L.card ≤ q := (omissions ht hr.le hs hs' (by omega : t ≤ l)).trans hq
  obtain ⟨w,h₀,hw⟩ := hw
  obtain ⟨y,z,hc,hy,hend⟩ := scan_sound hm L hL h₀ hw
  have mark : Marks (Pivot S) l y := by
    intro j i hj hi
    by_contra hne
    exact hy i (by omega) hi (mem_image.mpr
      ⟨j,mem_topMissing.mpr ⟨by omega,hne⟩,by omega⟩)
  let M := (topMissing X (n-t)).image (fun i => i.val-t)
  have hM : M.card ≤ q := (omissions ht hr.le hx hx' le_rfl).trans hq
  have hit (a : ℕ) (ha : a < m) (h : a ∉ M) : Pivot X ⟨t+a,by omega⟩ := by
    by_contra hne
    exact h (mem_image.mpr ⟨⟨t+a,by omega⟩,mem_topMissing.mpr
      ⟨by simp; omega,hne⟩,by simp⟩)
  by_contra bad
  have one (a : ℕ) (ha : 0 < a) (hb : a < m) (h : alone m u y a tie = true) : a ∈ M := by
    by_contra hno
    have hp := hit a hb hno
    simp only [alone,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
    rcases h with h|⟨⟨⟨hh,ha'⟩,hzero⟩,htop⟩
    · apply bad
      refine .inl ⟨⟨t+a,by omega⟩,hp,by simp; omega,?_⟩
      simpa only [Nat.add_sub_cancel_left] using single_ok hn hu mark h hmu
    · have := he hh
      obtain ⟨j,hj,hv⟩ := mem_image.mp (hend htop)
      have hmiss := mem_topMissing.mp hj
      have hj' : j.val = t+a := by omega
      have heq : j = ⟨t+a,by omega⟩ := Fin.ext hj'
      exact htie ⟨t,by omega⟩ j rfl (by omega)
        (mark _ _ (by simp; omega) hzero) hmiss.2 (heq.symm ▸ hp)
  have two (a b c r : ℕ) (ha : 0 < a) (hab : a < b) (hb : b < m)
      (h : paired m u y a b c r = true) : a ∈ M ∨ b ∈ M := by
    by_contra! hno
    apply bad
    refine .inr ⟨⟨t+a,by omega⟩,⟨t+b,by omega⟩,hit a (by omega) hno.1,hit b hb hno.2,
      by simp; omega,by simp; omega,?_⟩
    simpa only [Nat.add_sub_cancel_left] using pair_ok hn hu mark hmu hab h
  have hc' := fresh_count M one two hc M (fun _ h _ => h)
  omega

end TongWorld.ArithmeticCuts.Pencil.Duo
