import UniqueCFT.Conformal.Magnetic.HeatStandard
import UniqueCFT.Conformal.Magnetic.HeatError
import UniqueCFT.Conformal.Magnetic.HeatSpatial
import UniqueCFT.Conformal.Magnetic.HeatSpacetime
import UniqueCFT.Lattice.Signed.Proof
import UniqueCFT.Lattice.Signed.Local

open UniqueCFT QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Diamond.Domain.Magnetic.Plane

open QFTInfra.Foundation Coupling

theorem realEstimate (ν : CriticalState) :
    ∃ b C ζ : ℝ, 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧
    ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel},
      IsSubsequentialScalingLimit ν p a μ → RepresentsSeparatedMoments μ K →
      ∀ (o : Point 2) {r R : ℝ}, 0 < r → b*r < R → ∀ U V : Set (Point 2),
        (∀ x ∈ U, dist x o ≤ r) → (∀ x ∈ V, R ≤ dist x o) →
      Signed.Estimate μ.toMeasure (localField U) (localField V)
        (C * Real.sqrt (radial K R / radial K r))
        (C * (r/R)^ζ * (radial K R / radial K r)) :=
  Signed.exists_local_determinant ν (Mixing.signedDeterminant ν)

#print axioms realEstimate
#print axioms Profile.regular_radial
#print axioms Profile.local_bound_radial
#print axioms Profile.standard_overlap
#print axioms standardVector_limit
#print axioms standardVector_energy_limit
#print axioms standardVector_power
#print axioms heatPoint_derivative
#print axioms heatPoint_ne_zero
#print axioms heatPoint_norm
#print axioms smearing
#print axioms heatedPoint_of_smearing

#print axioms UniqueCFT.Magnetic.heat_error
