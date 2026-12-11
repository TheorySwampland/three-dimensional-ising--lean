module

public import NonGaussianQFT.Current.Fourth
public import NonGaussianQFT.Reduction
public import NonGaussianQFT.Thermodynamic

/-! Reduction to a growth estimate for the critical box susceptibility. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter
open scoped Topology

/-- The finite-current cumulant estimate passes to every critical free state. -/
theorem CriticalState.hasFourthCumulantBound (ν : CriticalState) :
    HasFourthCumulantBound ν :=
  ν.hasFourthCumulantBound_of_finite fun g => g.hasCumulantBound

/-- A single strictly increasing integer sequence suffices for the OS limit,
a separated fourth cumulant, and every change of probe. -/
theorem HasSupervolumeSusceptibility.exists_fourthTangent {ν : CriticalState}
    (h : HasSupervolumeSusceptibility ν) :
    ∃ (N : ℕ → ℕ) (μ : FieldLaw), FourthTangent ν N μ :=
  ν.exists_fourthTangent_of_lattice_bounds h ν.hasFourthCumulantBound

/-- The conclusion of Proposition B follows from supervolume growth of
the squared susceptibility at a single critical state. -/
theorem exists_non_gaussian_qft_limit_of_susceptibility {ν : CriticalState}
    (h : HasSupervolumeSusceptibility ν) :
    ∃ (ν : CriticalState) (μ : FieldLaw), IsQFTTangent ν μ ∧ HasSeparatedConnectedMoment μ :=
  exists_non_gaussian_qft_limit_of_lattice_bounds ν h ν.hasFourthCumulantBound

/-- The auxiliary assertion follows for every normalization probe. -/
theorem Auxiliary.NonGaussianity.exists_nonGaussian_tangent_of_susceptibility
    (ν : CriticalState) (p : NormalizationProbe) (h : HasSupervolumeSusceptibility ν) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsProbeTangent ν p a μ ∧ HasNonGaussianMarginal μ :=
  exists_nonGaussian_tangent_of_lattice_bounds ν p h ν.hasFourthCumulantBound

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
