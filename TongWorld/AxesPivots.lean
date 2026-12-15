import TongWorld.AxesCross
import TongWorld.AxesSelect

/-! # Choosing compatible leading positions in the three input kernels -/

namespace TongWorld.ArithmeticCuts
open Matrix Finset
variable {n R : ℕ} {K : Type*} [Field K]

/-- Two clean slices and matching blocks of kernel vectors. -/
def AxesChoice (R : ℕ) (A : Fin n → Fin n → Fin n → K) : Prop :=
  ∃ t q : ℕ, 0 < t ∧ t < R ∧ 2*t ≤ q ∧ q ≤ n-t ∧ AxesPivot A t ∧ AxesPivot A q ∧
    ∀ i : Fin t, AxesPivot (fun j k l => A l j k) (n-q+i.val) ∧
      AxesPivot (fun j k l => A k l j) (n-q+i.val)

private theorem axes_oriented {t : ℕ} (hn : 2*R ≤ n) (hb : R + R^2 / 2 ≤ n)
    (A B : Fin n → Fin n → Fin n → K)
    (he : ∀ i j k, A i j k + B i j k = if i.val+j.val+k.val=n-1 then 1 else 0)
    (ha₁ : (Matrix.of fun i (jk : Fin n × Fin n) => A i jk.1 jk.2).rank ≤ R)
    (ha₂ : (Matrix.of fun i (jk : Fin n × Fin n) => A jk.2 i jk.1).rank ≤ R)
    (ha₃ : (Matrix.of fun i (jk : Fin n × Fin n) => A jk.1 jk.2 i).rank ≤ R)
    (hb₂ : (Matrix.of fun i (jk : Fin n × Fin n) => B jk.2 i jk.1).rank < n)
    (hb₃ : (Matrix.of fun i (jk : Fin n × Fin n) => B jk.1 jk.2 i).rank < n)
    (ht : AxesPivot A t) (hx' : ∀ i < t, ¬ AxesPivot A i)
    (hy' : ∀ i < t, ¬ AxesPivot (fun j k l => A l j k) i)
    (hz' : ∀ i < t, ¬ AxesPivot (fun j k l => A k l j) i) : AxesChoice R A := by
  obtain ⟨X,hx,hX⟩ := axes_missing A ha₁
  obtain ⟨Y,hy,hY⟩ := axes_missing (fun j k l => A l j k) ha₂
  obtain ⟨Z,hz,hZ⟩ := axes_missing (fun j k l => A k l j) ha₃
  obtain ⟨s,hs⟩ := axes_defect (fun j k l => B l j k) hb₂
  obtain ⟨u,hu⟩ := axes_defect (fun j k l => B k l j) hb₃
  have hs' := axes_cross (fun i j k => he i j k) ht hs.swap
  have hu' := axes_cross (fun i j k => by rw [he]; exact if_congr (by omega) rfl rfl)
    ht.swap hu
  obtain ⟨y,hsy,hyn,hym⟩ := axes_lost (A := fun j k l => A l j k)
    (fun i j k => by rw [he]; exact if_congr (by omega) rfl rfl) hs
  obtain ⟨z,huz,hzn,hzm⟩ := axes_lost (A := fun j k l => A k l j)
    (fun i j k => by rw [he]; exact if_congr (by omega) rfl rfl) hu
  have ht' : t < n := by
    obtain ⟨_,⟨⟨a,rfl,_⟩,_⟩,_⟩ := ht
    exact a.isLt
  have hxl : ∀ i < t, i ∈ X := fun i hi => (hX i (hi.trans ht')).mpr (hx' i hi)
  have hyl : ∀ i < t, i ∈ Y := fun i hi => (hY i (hi.trans ht')).mpr (hy' i hi)
  have hzl : ∀ i < t, i ∈ Z := fun i hi => (hZ i (hi.trans ht')).mpr (hz' i hi)
  have hyh := (hY y hyn).mpr hym
  have hzh := (hZ z hzn).mpr hzm
  have htR : t ≤ R := by
    have hsub : range t ⊆ X := fun i hi => hxl i (mem_range.mp hi)
    simpa only [card_range] using (card_le_card hsub).trans hx
  have htr : t < R := by
    have hsub : insert y (range t) ⊆ Y := insert_subset hyh fun i hi => hyl i (mem_range.mp hi)
    have h := (card_le_card hsub).trans hy
    rw [card_insert_of_not_mem (by rw [mem_range]; omega),card_range] at h
    exact h
  obtain ⟨q,hq,hq',hqX,hqYZ⟩ := axes_select hb (by omega) X Y Z hx hy hz hxl hyl hzl
    ⟨y,hyh,by omega⟩ ⟨z,hzh,by omega⟩
  refine ⟨t,q,by omega,htr,hq,hq',ht,?_,?_⟩
  · exact not_not.mp (fun h => hqX ((hX q (by omega)).mpr h))
  · intro i
    obtain ⟨hi,hj⟩ := hqYZ i
    exact ⟨not_not.mp (fun h => hi ((hY _ (by omega)).mpr h)),
      not_not.mp (fun h => hj ((hZ _ (by omega)).mpr h))⟩

/-- At sufficiently large order, at least one cyclic ordering admits a pair
of shifts and matching end positions in the two other modes. -/
theorem axes_pivots (hR : 2 ≤ R) (hn : 2*R ≤ n) (hb : R + R^2 / 2 ≤ n)
    (A B : Fin n → Fin n → Fin n → K)
    (he : ∀ i j k, A i j k + B i j k = if i.val+j.val+k.val=n-1 then 1 else 0)
    (ha₁ : (Matrix.of fun i (jk : Fin n × Fin n) => A i jk.1 jk.2).rank ≤ R)
    (ha₂ : (Matrix.of fun i (jk : Fin n × Fin n) => A jk.2 i jk.1).rank ≤ R)
    (ha₃ : (Matrix.of fun i (jk : Fin n × Fin n) => A jk.1 jk.2 i).rank ≤ R)
    (hb₁ : (Matrix.of fun i (jk : Fin n × Fin n) => B i jk.1 jk.2).rank < n)
    (hb₂ : (Matrix.of fun i (jk : Fin n × Fin n) => B jk.2 i jk.1).rank < n)
    (hb₃ : (Matrix.of fun i (jk : Fin n × Fin n) => B jk.1 jk.2 i).rank < n) :
    AxesChoice R A ∨ AxesChoice R (fun i j k => A k i j) ∨ AxesChoice R (fun i j k => A j k i) := by
  classical
  have hr : 0 < R := lt_of_lt_of_le (by decide : 0 < 2) hR
  have h : ∃ i, AxesPivot A i ∨ AxesPivot (fun j k l => A l j k) i ∨
      AxesPivot (fun j k l => A k l j) i := by
    obtain ⟨i,hi⟩ := axes_defect A (ha₁.trans_lt ((show R < 2*R by simpa only [two_mul] using Nat.lt_add_of_pos_right hr).trans_le hn))
    exact ⟨i,.inl hi⟩
  have hx : ∀ i < Nat.find h, ¬ AxesPivot A i :=
    fun i hi hp => Nat.find_min h hi (.inl hp)
  have hy : ∀ i < Nat.find h, ¬ AxesPivot (fun j k l => A l j k) i :=
    fun i hi hp => Nat.find_min h hi (.inr (.inl hp))
  have hz : ∀ i < Nat.find h, ¬ AxesPivot (fun j k l => A k l j) i :=
    fun i hi hp => Nat.find_min h hi (.inr (.inr hp))
  rcases Nat.find_spec h with ht | ht | ht
  · exact .inl (axes_oriented hn hb A B he ha₁ ha₂ ha₃ hb₂ hb₃ ht hx hy hz)
  · exact .inr (.inl (axes_oriented hn hb (fun i j k => A k i j) (fun i j k => B k i j)
      (fun i j k => by rw [he]; exact if_congr (by omega) rfl rfl) ha₂ ha₃ ha₁ hb₃ hb₁ ht hy hz hx))
  · exact .inr (.inr (axes_oriented hn hb (fun i j k => A j k i) (fun i j k => B j k i)
      (fun i j k => by rw [he]; exact if_congr (by omega) rfl rfl) ha₃ ha₁ ha₂ hb₁ hb₂ ht hz hx hy))

end TongWorld.ArithmeticCuts
