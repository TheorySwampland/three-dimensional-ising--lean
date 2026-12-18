module

public import StressTensor.Local.RotatedMode.Geometry
public import StressTensor.Primary.Rotation.Skew

/-! Invariance of the Fourier derivative follows by differentiating the
already established characteristic identity in the original magnetic
normalization. The affine Ward generator transforms by conjugation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedMode

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial
open StressTensor.Primary.Rotation (field_ward rigid_cosine)
open StressTensor.Local.Fourier (pairing field)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ}

/-- Rigid invariance of a sine times a linear field response. -/
theorem pairing_pull (h : IsMagneticCFTLimit ν z μ W Δ) (g : Rigid) (φ ψ : RealTest) :
    pairing μ φ ψ = pairing μ (g.pull φ) (g.pull ψ) := by
  have he : (fun t : ℝ => fieldCosine μ (g.pull φ + t • g.pull ψ)) =
      (fun t : ℝ => fieldCosine μ (φ + t • ψ)) := by
    funext t
    rw [← map_smul, ← map_add, rigid_cosine h g]
  have hi := Ward.integrable_products h.1
  have hd := hasDerivAt_fieldCosine_line hi (g.pull φ) (g.pull ψ)
  rw [he] at hd
  exact neg_injective ((hasDerivAt_fieldCosine_line hi φ ψ).unique hd)

theorem pull_deriv (g : Rigid) (hg : g.shift = 0) (φ : RealTest) (x v : Point 2) :
    fderiv ℝ (g.pull φ) x v = fderiv ℝ φ (g.motion x) (g.Q.mulVec v) := by
  let L : Point 2 →L[ℝ] Point 2 := g.Q.toLin'.toContinuousLinearMap
  have he : ⇑(g.pull φ) = ⇑φ ∘ L := by
    funext y
    rw [g.pull_apply, g.motion_apply, hg, add_zero]
    rfl
  rw [he, ((φ.differentiable (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv,
    g.motion_apply, hg, add_zero]
  rfl

theorem push_velocity (g : Rigid) (hg : g.shift = 0) (A : Tensor) (x : Point 2) :
    g.Q.mulVec ((transform g.Q.transpose A).mulVec x) = A.mulVec (g.motion x) := by
  rw [g.motion_apply, hg, add_zero, transform, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_eq_one_comm.mp g.orthogonal, one_mul]

/-- Neither symmetry nor tracelessness is needed for the first-order identity. -/
theorem ward_pull (g : Rigid) (hg : g.shift = 0) (A : Tensor) (γ : ℝ)
    {M : ℕ} {φ : RealTest} (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    g.pull (wardTest 0 (field M A) φ + γ • φ) =
      wardTest 0 (field (2 * M) (transform g.Q.transpose A)) (g.pull φ) + γ • g.pull φ := by
  have hQ : g.Q.transpose.transpose * g.Q.transpose = 1 := by
    rw [Matrix.transpose_transpose, mul_eq_one_comm.mp g.orthogonal]
  ext x
  rw [g.pull_apply, field_ward hφ, field_ward (pull_support g hg hφ),
    pull_deriv g hg, push_velocity g hg, TwoPoint.transform_trace hQ, g.pull_apply]

theorem householder_symm (u : Point 2) : (householder u).transpose = householder u := by
  simp only [householder, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

theorem reflected_ward (u : Point 2) (A : Tensor) (γ : ℝ)
    {M : ℕ} {φ : RealTest} (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    (mirror u).pull (wardTest 0 (field M A) φ + γ • φ) =
      wardTest 0 (field (2 * M) (transform (householder u) A)) ((mirror u).pull φ) +
        γ • (mirror u).pull φ := by
  have he := ward_pull (mirror u) rfl A γ hφ
  rw [show (mirror u).Q = householder u from rfl, householder_symm] at he
  exact he

theorem pairing_gain_eq (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor) (γ : ℝ)
    {M : ℕ} {φ : RealTest} (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    pairing μ φ (wardTest 0 (field M A) φ + γ • φ) =
      pairing μ ((mirror u).pull φ)
        (wardTest 0 (field (2 * M) (transform (householder u) A)) ((mirror u).pull φ) +
          γ • (mirror u).pull φ) := by
  rw [pairing_pull h (mirror u), reflected_ward u A γ hφ]

theorem pairing_eq (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    {M : ℕ} {φ : RealTest} (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    pairing μ φ (wardTest 0 (field M A) φ) =
      pairing μ ((mirror u).pull φ)
        (wardTest 0 (field (2 * M) (transform (householder u) A)) ((mirror u).pull φ)) := by
  simpa only [zero_smul, add_zero] using pairing_gain_eq h u A 0 hφ

end StressTensor.Local.RotatedMode
end
