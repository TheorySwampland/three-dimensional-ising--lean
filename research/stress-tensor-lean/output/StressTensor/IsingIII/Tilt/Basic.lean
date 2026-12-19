module

public import QFTInfra.WightmanAxiom.CovariantTensor
public import UniqueCFT.Conformal.Diamond.BoostGeometry
public import UniqueCFT.Conformal.Spectrum.Rotation

/-! Finite components along a fixed boost direction. The unitary acts
on the original joint domain. Only real rapidities occur in the field
identities, and each label may use its own neighborhood of zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open UniqueCFT UniqueCFT.GNS.Spectrum

def proj (v : Circle) (x : Point 2) : ℝ :=
  (v : ℂ).re * x 1 + (v : ℂ).im * x 2

def clock (v : Circle) (t : ℝ) (x : Point 2) : ℝ :=
  Real.cos t * x 0 + Real.sin t * proj v x

/-- The positive boost in a spatial unit direction. -/
def L (v : Circle) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  SpatialRotation.matrix v⁻¹ * Diamond.boostMatrix 0 t * SpatialRotation.matrix v

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Component law at a real Lorentz matrix. -/
def Transforms (J : JointField 2 H Λ) (U : H ≃ₗᵢ[ℂ] H) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (l : Λ) {m : ℕ} (k : Fin m → Λ) (d : Fin m → ℂ) : Prop :=
  ∀ f g : SchwartzMap (Point 2) ℂ, (∀ x, g x = f ((metricAdjoint A).mulVec x)) →
    ∀ x y : J.domain, U x.val = y.val →
      U (J.act l f x).val = ∑ b, d b • (J.act (k b) g y).val

def FiniteAction (J : JointField 2 H Λ) (v : Circle) (U : ℝ → H ≃ₗᵢ[ℂ] H) (l : Λ) : Prop :=
  ∃ (m : ℕ) (k : Fin m → Λ) (D : Fin m → ℂ → ℂ),
    (∀ b, AnalyticAt ℂ (D b) 0) ∧
    ∀ᶠ t : ℝ in 𝓝 0, Transforms J (U t) (L v t) l k (fun b => D b t)

def Covariant (J : JointField 2 H Λ) : Prop :=
  ∀ v : Circle, ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
    (∀ t, J.Preserves (U t)) ∧ ∀ l, FiniteAction J v U l

/-- The marked scalar and tensor use the same unitaries as every
other label. Their transformations have the usual fixed coefficients. -/
def Marked (J : JointField 2 H Λ) (σ : Λ) (τ : JointField.TensorLabel 2 Λ) : Prop :=
  ∀ v : Circle, ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
    (∀ t, J.Preserves (U t) ∧ J.TransformsScalar (U t) (L v t) σ ∧
      J.TransformsTensor (U t) (L v t) τ) ∧
    ∀ l, FiniteAction J v U l

theorem Marked.covariant {J : JointField 2 H Λ} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    (h : Marked J σ τ) : Covariant J := by
  intro v
  obtain ⟨U, hU, hf⟩ := h v
  exact ⟨U, fun t => (hU t).1, hf⟩

end StressTensor.IsingIII.Tilt
end
