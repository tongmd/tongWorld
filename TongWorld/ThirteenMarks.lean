import TongWorld.ThirteenTables
import TongWorld.OddDetect

/-! # Leading positions and coverage at order thirteen -/

set_option Elab.async false

namespace TongWorld.ArithmeticCuts.TriCut.ThirteenPairs

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private theorem low : ∀ a : Fin 13, a.val ≤ 6 →
    ∀ b : Fin 13, a < b →
    ∃ x ∈ labels, x &&& (2^a.val ||| 2^b.val) = x := by
  decide +kernel

private theorem marks {K : Type*} [Field K] {A : Table 13 K} (ha : (flat A).rank ≤ 11)
    (h : LowAt 6 A) : ∃ x ∈ labels, Contains (orders A) x := by
  obtain ⟨e,hl,hp⟩ := odd_marks (k:=2) (by omega : (flat A).rank + 2 ≤ 13) h
  obtain ⟨x,hx,hb⟩ := low (e 0) hl (e 1) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  have ht := congrArg (fun y : ℕ => y.testBit i.val) hb
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,hi,Bool.true_and,
    Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,or_assoc] at ht
  rcases ht with rfl|rfl
  · exact hp 0
  · exact hp 1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem pairs_coverage : RowsCover labels bank := by
  unfold RowsCover
  decide +kernel

theorem pairs_low_detect (K : Type*) [Field K] : LowDetect 6 11 9 K 13 :=
  low_detect_of_bank pairs_coverage pairs_verified marks

end TongWorld.ArithmeticCuts.TriCut.ThirteenPairs

namespace TongWorld.ArithmeticCuts.TriCut.ThirteenTriples

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private theorem low : ∀ a : Fin 13, a.val ≤ 6 →
    ∀ b : Fin 13, a < b → ∀ c : Fin 13, b < c →
    ∃ x ∈ labels, x &&& (2^a.val ||| 2^b.val ||| 2^c.val) = x := by
  decide +kernel

private theorem marks {K : Type*} [Field K] {A : Table 13 K} (ha : (flat A).rank ≤ 10)
    (h : LowAt 6 A) : ∃ x ∈ labels, Contains (orders A) x := by
  obtain ⟨e,hl,hp⟩ := odd_marks (k:=3) (by omega : (flat A).rank + 3 ≤ 13) h
  obtain ⟨x,hx,hb⟩ := low (e 0) hl (e 1) (e.strictMono (by decide)) (e 2) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  have ht := congrArg (fun y : ℕ => y.testBit i.val) hb
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,hi,Bool.true_and,
    Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,or_assoc] at ht
  rcases ht with rfl|rfl|rfl
  · exact hp 0
  · exact hp 1
  · exact hp 2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem triples_coverage : RowsCover labels bank := by
  unfold RowsCover
  decide +kernel

theorem triples_low_detect (K : Type*) [Field K] : LowDetect 6 10 10 K 13 :=
  low_detect_of_bank triples_coverage triples_verified marks

end TongWorld.ArithmeticCuts.TriCut.ThirteenTriples

namespace TongWorld.ArithmeticCuts.TriCut.ThirteenQuads

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private theorem low : ∀ a : Fin 13, a.val ≤ 6 →
    ∀ b : Fin 13, a < b → ∀ c : Fin 13, b < c → ∀ d : Fin 13, c < d →
    ∃ x ∈ labels, x &&& (2^a.val ||| 2^b.val ||| 2^c.val ||| 2^d.val) = x := by
  decide +kernel

private theorem marks {K : Type*} [Field K] {A : Table 13 K} (ha : (flat A).rank ≤ 9)
    (h : LowAt 6 A) : ∃ x ∈ labels, Contains (orders A) x := by
  obtain ⟨e,hl,hp⟩ := odd_marks (k:=4) (by omega : (flat A).rank + 4 ≤ 13) h
  obtain ⟨x,hx,hb⟩ := low (e 0) hl (e 1) (e.strictMono (by decide)) (e 2) (e.strictMono (by decide)) (e 3) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  have ht := congrArg (fun y : ℕ => y.testBit i.val) hb
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,hi,Bool.true_and,
    Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,or_assoc] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem quads_coverage : RowsCover labels bank := by
  unfold RowsCover
  decide +kernel

theorem quads_low_detect (K : Type*) [Field K] : LowDetect 6 9 11 K 13 :=
  low_detect_of_bank quads_coverage quads_verified marks

end TongWorld.ArithmeticCuts.TriCut.ThirteenQuads

namespace TongWorld.ArithmeticCuts.TriCut.ThirteenQuints

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
private theorem low : ∀ a : Fin 13, a.val ≤ 6 →
    ∀ b : Fin 13, a < b → ∀ c : Fin 13, b < c → ∀ d : Fin 13, c < d → ∀ e : Fin 13, d < e →
    ∃ x ∈ labels, x &&& (2^a.val ||| 2^b.val ||| 2^c.val ||| 2^d.val ||| 2^e.val) = x := by
  decide +kernel

private theorem marks {K : Type*} [Field K] {A : Table 13 K} (ha : (flat A).rank ≤ 8)
    (h : LowAt 6 A) : ∃ x ∈ labels, Contains (orders A) x := by
  obtain ⟨e,hl,hp⟩ := odd_marks (k:=5) (by omega : (flat A).rank + 5 ≤ 13) h
  obtain ⟨x,hx,hb⟩ := low (e 0) hl (e 1) (e.strictMono (by decide)) (e 2) (e.strictMono (by decide)) (e 3) (e.strictMono (by decide)) (e 4) (e.strictMono (by decide))
  refine ⟨x,hx,fun i hi => ?_⟩
  have ht := congrArg (fun y : ℕ => y.testBit i.val) hb
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,hi,Bool.true_and,
    Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,or_assoc] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3
  · exact hp 4

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
private theorem plane0 : ∀ x ∈ labels.take 16,
    coverRow labels bank x = 2^(labels.length*labels.length)-1 := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
private theorem plane1 : ∀ x ∈ (labels.drop 16).take 16,
    coverRow labels bank x = 2^(labels.length*labels.length)-1 := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
private theorem plane2 : ∀ x ∈ (labels.drop 32).take 16,
    coverRow labels bank x = 2^(labels.length*labels.length)-1 := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
private theorem plane3 : ∀ x ∈ (labels.drop 48).take 16,
    coverRow labels bank x = 2^(labels.length*labels.length)-1 := by
  decide +kernel

theorem quints_coverage : RowsCover labels bank := by
  intro x h
  rcases List.mem_append.mp (show x ∈ labels.take 16 ++ labels.drop 16 from by
    rwa [List.take_append_drop]) with h|h
  · exact plane0 x h
  rcases List.mem_append.mp (show x ∈ (labels.drop 16).take 16 ++ (labels.drop 16).drop 16 from by
    rwa [List.take_append_drop]) with h|h
  · exact plane1 x h
  rw [List.drop_drop] at h
  rcases List.mem_append.mp (show x ∈ (labels.drop 32).take 16 ++ (labels.drop 32).drop 16 from by
    rwa [List.take_append_drop]) with h|h
  · exact plane2 x h
  rw [List.drop_drop] at h
  rcases List.mem_append.mp (show x ∈ (labels.drop 48).take 16 ++ (labels.drop 48).drop 16 from by
    rwa [List.take_append_drop]) with h|h
  · exact plane3 x h
  rw [List.drop_drop] at h
  have hx : labels.drop 64 = [] := by decide
  change x ∈ labels.drop 64 at h
  rw [hx] at h
  exact (List.not_mem_nil h).elim

theorem quints_low_detect (K : Type*) [Field K] : LowDetect 6 8 12 K 13 :=
  low_detect_of_bank quints_coverage quints_verified marks

end TongWorld.ArithmeticCuts.TriCut.ThirteenQuints
