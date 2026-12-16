module

public import UniqueCFT.Lattice.Signed.LiftTransfer
public import UniqueCFT.Lattice.Signed.LiftBound

/-!
# The signed magnetic determinant for general local L¹ observables

The radii, physical regions and field law are chosen after the constants.
No exponent or dilation symmetry of a limiting field is assumed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Coupling QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- The estimates hold at arbitrary positions, in particular for the
unbounded exterior of a ball, with the same small-scale gain. -/
theorem exists_local_determinant (ν : CriticalState) (hν : Mixing.SignedDeterminant ν) :
    ∃ b C ζ : ℝ, 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧
    ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel},
      IsSubsequentialScalingLimit ν p a μ → RepresentsSeparatedMoments μ K →
      ∀ (o : Point 2) {r R : ℝ}, 0 < r → b*r < R → ∀ U V : Set (Point 2),
        (∀ x ∈ U, dist x o ≤ r) → (∀ x ∈ V, R ≤ dist x o) →
      Estimate μ.toMeasure (localField U) (localField V)
        (C * Real.sqrt (radial K R / radial K r))
        (C * (r/R)^ζ * (radial K R / radial K r)) := by
  obtain ⟨b, C, ζ, hb, hC, hζ, he⟩ := exists_physical_determinant ν hν
  refine ⟨b, C, ζ, hb, hC, hζ, ?_⟩
  intro p a μ K hμ hK o r R hr hsep U V hU hV
  exact estimate_of_physical hμ (mul_nonneg hC.le (Real.sqrt_nonneg _))
    (he hμ hK o hr hsep U V hU hV)

end UniqueCFT.Signed

end
