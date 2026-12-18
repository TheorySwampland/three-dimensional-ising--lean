module

public import StressTensor.KernelScale.Basic
public import UniqueCFT.Conformal.Radial.MirrorPrimary
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated

/-! Exterior point responses before any identification of a microscopic
stress. The exterior is the completed local magnetic L² space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

/-- The exterior of the Euclidean unit ball, on the original magnetic law. -/
abbrev Outer (μ : FieldLaw) := ↥(KernelScale.space μ (outside 1))

/-- A continuous linear response on exterior tests for each polarization.
The locality condition is tested only on vectors invisible to the interior. -/
structure ExteriorForm (μ : FieldLaw) where
  eval : Tensor →ₗ[ℝ] (Outer μ →L[ℝ] ℝ)
  localize : ∀ A (G : Outer μ),
    (∀ F ∈ localSpace μ (inside 1), ⟪F,G.val⟫ = 0) → eval A G = 0

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)

def outerSpin (G : Outer μ) : Outer μ :=
  ⟨spinLp hμ G.val, spinLp_local hμ G.property⟩

def outerReflect (y : Point 2) (G : Outer μ) : Outer μ :=
  ⟨reflectLp hμ y G.val, reflectLp_outside hμ y G.property⟩

/-- A positive time in the radial semigroup acts on tests by the
opposite time, moving their support farther from the origin. -/
def outerMove {t : ℝ} (ht : 0 ≤ t) (G : Outer μ) : Outer μ :=
  ⟨move hs (-t) G.val, outward hs ht G.property⟩

/-- The local insertion's symmetry and similarity laws on exterior
tests. These hypotheses involve neither lattice calibrations nor
pointwise convergence of disjoint microscopic products. -/
structure Response extends ExteriorForm μ where
  spinFlip : ∀ A G, eval A (outerSpin hμ G) = eval A G
  mirror : ∀ y A G, eval (transform (householder y) A) G = eval A (outerReflect hμ y G)
  symmetric : ∀ A G, eval A.transpose G = eval A G
  dilate : ∀ A (t : ℝ) (ht : 0 ≤ t) G,
    eval A (outerMove hs ht G) = Real.exp (-t*3) * eval A G

end StressTensor.Native
end
