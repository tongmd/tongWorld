import TongWorld.MetricFamilies

/-! # Locality of the metric connection and compact variations -/
namespace TongWorld
open Filter
open scoped Topology Matrix

theorem leviCivita_congr_germ {n : ℕ}
    (g h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (he : g =ᶠ[𝓝 x] h) (a b c : Fin n) :
    leviCivitaConnection g a b c x = leviCivitaConnection h a b c x := by
  have hv : g x = h x := he.eq_of_nhds
  have hd (i j k : Fin n) : partialD (fun y => g y i j) k x =
      partialD (fun y => h y i j) k x := by
    have hej : (fun y => g y i j) =ᶠ[𝓝 x] (fun y => h y i j) :=
      he.mono (fun y hy => congrArg (fun M => M i j) hy)
    exact congrArg (fun L => L (Pi.single k 1)) (hej.fderiv_eq (𝕜 := ℝ))
  simp only [leviCivitaConnection, lowerChristoffel, hv, hd]

theorem saturatedMetric_germ_outside_support {n : ℕ}
    (g h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (δ ε : ℝ)
    (x : Fin n → ℝ) (hx : x ∉ tsupport h) : saturatedMetric g h δ ε =ᶠ[𝓝 x] g := by
  have hz := not_mem_tsupport_iff_eventuallyEq.mp hx
  filter_upwards [hz] with y hy
  simp only [saturatedMetric, hy, smul_zero, add_zero, Pi.zero_apply]

theorem inverse_saturatedMetric_germ_outside_support {n : ℕ}
    (q h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (δ ε : ℝ)
    (x : Fin n → ℝ) (hx : x ∉ tsupport h) :
    (fun y => (saturatedMetric q h δ ε y)⁻¹) =ᶠ[𝓝 x] (fun y => (q y)⁻¹) :=
  (saturatedMetric_germ_outside_support q h δ ε x hx).mono
    (fun _ hy => congrArg (fun M => M⁻¹) hy)

/-- A compact metric perturbation changes neither the connection nor its
parameter derivative outside the perturbation's support. -/
theorem saturated_connectionParameterD_zero {n : ℕ}
    (q h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (x : Fin n → ℝ) (hx : x ∉ tsupport h) (t : ℝ) (a b c : Fin n) :
    connectionParameterD
      (fun ε => leviCivitaConnection (fun y => (saturatedMetric q h δ ε y)⁻¹))
      t a b c x = 0 := by
  have he : (fun ε => leviCivitaConnection
      (fun y => (saturatedMetric q h δ ε y)⁻¹) a b c x) =
      fun _ : ℝ => leviCivitaConnection (fun y => (q y)⁻¹) a b c x := by
    funext ε
    exact leviCivita_congr_germ _ _ x
      (inverse_saturatedMetric_germ_outside_support q h δ ε x hx) a b c
  unfold connectionParameterD parameterD
  rw [he, deriv_const]

end TongWorld
