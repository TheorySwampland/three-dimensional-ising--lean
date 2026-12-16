module

public import UniqueCFT.Lattice.BubbleDichotomy
import UniqueCFT.Lattice.HarmonicExclusion

/-! Unconditional strict sliding powers from the original Ising lattice.
The radial estimate holds separately for every tangent. Passing to
subsequences makes the one-step estimate uniform at large radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- Distance times radial covariance decreases strictly on every tangent. -/
theorem radial_strict_anti {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    StrictAntiOn (fun t => t * radial K t) (Set.Ioi 0) :=
  strict_anti_of_not_coulomb hμ hK (fun A _ => not_coulomb hμ hK A)

/-- Every probe witnesses strict decay between separations one and two. -/
theorem radial_drop (ν : CriticalState) (p : NormalizationTest) : RadialDrop ν p := by
  apply radial_drop_of_strict_anti
  intro a μ K ht hK
  exact radial_strict_anti ht hK

/-- Two-sided strict powers for the axial lattice two-point function. -/
theorem axial_sliding_power (ν : CriticalState) : AxialSlidingPower ν :=
  RadialDrop.axial_sliding (radial_drop ν (Classical.arbitrary NormalizationTest))

/-- Two-sided strict powers for its square root in magnetic units. -/
theorem root_sliding_power (ν : CriticalState) : RootSlidingPower ν :=
  (axial_sliding_power ν).root

end UniqueCFT.TwoPoint
end
