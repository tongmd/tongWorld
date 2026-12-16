import TongWorld.TriPattern
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! # Polynomial changes of coordinates for three-slice minors -/

namespace TongWorld.ArithmeticCuts.TriCut
open Matrix Polynomial

abbrev Rows (n : ℕ) (R : Type*) := Fin n → Fin n → R

variable {n m : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def mix (T : Table n R) (U V W : Rows n R) : Table n R :=
  fun i j k => ∑ a, ∑ b, ∑ c, U i a * V j b * W k c * T a b c

def change (f : R →+* S) (T : Table n R) : Table n S :=
  fun i j k => f (T i j k)

def push (f : R →+* S) (U : Rows n R) : Rows n S := fun i j => f (U i j)

theorem change_mix (f : R →+* S) (T : Table n R) (U V W : Rows n R) :
    change f (mix T U V W) = mix (change f T) (push f U) (push f V) (push f W) := by
  funext i j k
  simp only [change,mix,push,map_sum,map_mul]

theorem map_test (f : R →+* S) (T : Table n R) (s : Fin 3 → Fin n) (u v : Arm n m) :
    f ((test s T u v).det) = (test s (change f T) u v).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply,test,cut,change,apply_ite f]

/-- Each coordinate change has polynomial entries in one indeterminate. -/
def PolyDetected (m : ℕ) (T : Table n R) : Prop :=
  ∃ (U V W : Rows n R[X]) (s : Fin 3 → Fin n) (u v : Arm n m),
    (test s (mix (change C T) U V W) u v).det ≠ 0

variable {K : Type*} [Field K] {B : Table n K}

theorem Detected.poly (h : Detected m B) : PolyDetected m B := by
  obtain ⟨U,V,W,s,u,v,he⟩ := h
  refine ⟨push C U,push C V,push C W,s,u,v,?_⟩
  rw [←change_mix,←map_test]
  exact (map_ne_zero C).mpr he

theorem PolyDetected.unscale {z : K} (h : PolyDetected m (z • B)) : PolyDetected m B := by
  obtain ⟨U,V,W,s,u,v,he⟩ := h
  refine ⟨fun i j => C z * U i j,V,W,s,u,v,?_⟩
  have h' : mix (change C B) (fun i j => C z * U i j) V W =
      mix (change C (z • B)) U V W := by
    funext i j k
    simp only [mix,change,Pi.smul_apply,smul_eq_mul,map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rwa [h']

end TongWorld.ArithmeticCuts.TriCut
