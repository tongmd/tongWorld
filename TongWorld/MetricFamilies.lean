import TongWorld.JointFieldCalculus
import TongWorld.PalatiniDivergence
import TongWorld.MetricAdmissibility

/-! # Nonlinear metric and connection families

Joint regularity supplies the parameter/spatial derivative interchange in
Ricci curvature. The connection is the actual Levi–Civita expression of the
metric family. -/
namespace TongWorld
open scoped BigOperators Matrix

theorem joint_lowerChristoffel_contDiff {n r : ℕ}
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ i j, ContDiff ℝ (r+1) (fun p : ℝ × (Fin n → ℝ) => g p.1 p.2 i j))
    (a b c : Fin n) :
    ContDiff ℝ r (fun p : ℝ × (Fin n → ℝ) => lowerChristoffel (g p.1) a b c p.2) := by
  exact contDiff_const.mul (((joint_partialD_contDiff (fun ε y => g ε y a c) (hg a c) b).add
    (joint_partialD_contDiff (fun ε y => g ε y a b) (hg a b) c)).sub
    (joint_partialD_contDiff (fun ε y => g ε y b c) (hg b c) a))

theorem joint_leviCivita_contDiff {n r : ℕ}
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ i j, ContDiff ℝ (r+1) (fun p : ℝ × (Fin n → ℝ) => g p.1 p.2 i j))
    (hdet : ∀ ε x, (g ε x).det ≠ 0) (a b c : Fin n) :
    ContDiff ℝ r (fun p : ℝ × (Fin n → ℝ) => leviCivitaConnection (g p.1) a b c p.2) := by
  have hinv := matrix_inv_field_contDiff (r+1) (fun p : ℝ × (Fin n → ℝ) => g p.1 p.2)
    hg (fun p => hdet p.1 p.2)
  unfold leviCivitaConnection Matrix.mulVec dotProduct
  apply ContDiff.sum
  intro d _
  exact ((hinv a d).of_le (by norm_cast; omega)).mul
    (joint_lowerChristoffel_contDiff g hg d b c)

noncomputable def connectionParameterD {n : ℕ}
    (Γ : ℝ → Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (t : ℝ) (a b c : Fin n) (x : Fin n → ℝ) : ℝ :=
  parameterD (fun ε y => Γ ε a b c y) t x

theorem connectionParameterD_contDiff {n : ℕ}
    (Γ : ℝ → Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hΓ : ∀ a b c, ContDiff ℝ 2 (fun p : ℝ × (Fin n → ℝ) => Γ p.1 a b c p.2))
    (t : ℝ) (a b c : Fin n) : ContDiff ℝ 1 (connectionParameterD Γ t a b c) := by
  exact (joint_parameterD_contDiff (r := 1) (fun ε y => Γ ε a b c y) (hΓ a b c)).comp
    (contDiff_const.prodMk contDiff_id)

theorem connectionParameterD_symmetric {n : ℕ}
    (Γ : ℝ → Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hsym : ∀ ε a b c x, Γ ε a b c x = Γ ε a c b x)
    (t : ℝ) (a b c : Fin n) (x : Fin n → ℝ) :
    connectionParameterD Γ t a b c x = connectionParameterD Γ t a c b x := by
  unfold connectionParameterD parameterD
  congr 1
  exact funext (fun ε => hsym ε a b c x)

/-- Actual curvature derivative for a nonlinear jointly C² connection family. -/
theorem connectionRicci_family_hasDerivAt {n : ℕ}
    (Γ : ℝ → Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hΓ : ∀ a b c, ContDiff ℝ 2 (fun p : ℝ × (Fin n → ℝ) => Γ p.1 a b c p.2))
    (t : ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun ε => connectionRicci (Γ ε) i j x)
      (ricciLinearVariation (Γ t) (connectionParameterD Γ t) i j x) t := by
  have hd (a b c : Fin n) := parameterD_hasDerivAt (fun ε y => Γ ε a b c y)
    ((hΓ a b c).differentiable (by norm_num)) t x
  have hdd (a b c k : Fin n) := parameterD_partialD_hasDerivAt
    (fun ε y => Γ ε a b c y) (hΓ a b c) t k x
  exact HasDerivAt.sum (u := Finset.univ) (fun k _ =>
    ((hdd k i j k).sub (hdd k i k j)).add
      (HasDerivAt.sum (u := Finset.univ) (fun l _ =>
        ((hd k k l).mul (hd l i j)).sub ((hd k j l).mul (hd l i k)))))

/-- Curvature variation of the constructed metric connection. The C³ metric
regularity entails all mixed differentiations used in the Ricci tensor. -/
theorem metricRicci_family_hasDerivAt {n : ℕ}
    (g : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ i j, ContDiff ℝ 3 (fun p : ℝ × (Fin n → ℝ) => g p.1 p.2 i j))
    (hdet : ∀ ε x, (g ε x).det ≠ 0) (t : ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun ε => connectionRicci (leviCivitaConnection (g ε)) i j x)
      (ricciLinearVariation (leviCivitaConnection (g t))
        (connectionParameterD (fun ε => leviCivitaConnection (g ε)) t) i j x) t := by
  exact connectionRicci_family_hasDerivAt _
    (fun a b c => joint_leviCivita_contDiff (r := 2) g hg hdet a b c) t i j x

end TongWorld
