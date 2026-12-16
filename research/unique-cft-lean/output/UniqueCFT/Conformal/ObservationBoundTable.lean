module

public import UniqueCFT.Conformal.ObservationBoundData
public import UniqueCFT.Conformal.ObservationBoundConformal
import UniqueCFT.Observation.Estimate
import UniqueCFT.Lattice.TwoPoint.Full

/-! Finite observation certificates imply conformal covariance of the
critical limit, without assuming any additional scale inequalities. -/

@[expose] public section
namespace UniqueCFT

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}

/-- Sum the table, remove the common attenuation, and keep the same
observable throughout the sequence of box sizes. -/
theorem Observation.TableBound.bound {w F : ℝ → ℝ}
    (ht : Observation.TableBound Δ (fun N h => w N * F h))
    (hw : Tendsto w atTop (𝓝 1)) (hlo : 1/2 < Δ) :
    ObservationBound (2 * Δ) (observationGain Δ) F := by
  apply ObservationBound.of_attenuated hw
  intro δ hδ hδ' j hj N M L h r
  obtain ⟨B, hB, hb⟩ := ht.eventually_table hlo hδ hδ' hj r
  refine ⟨Observation.estimateConstant B (2 * Δ), ?_⟩
  filter_upwards [hb] with k hk
  obtain ⟨w', hT⟩ := hk
  exact Observation.estimate (s := w'.scale hlo hδ j) hB hT

/-- Per-test finite certificates suffice to bound the bare field variation. -/
theorem CosineObservationTables.bound (ht : CosineObservationTables Δ μ)
    (hlo : 1/2 < Δ) (hhi : Δ < 3/2) : CosineObservationBound Δ μ := by
  intro f hf
  obtain ⟨V, hV⟩ := ht f hf
  exact hV.bound (observationAttenuation_one hhi V) hlo

/-- The microscopic tolerance and box limits have been discharged before
passing to the characteristic functional of the given scaling limit. -/
theorem CosineObservationTables.conformal (ht : CosineObservationTables Δ μ)
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K := by
  obtain ⟨hlo, hhi⟩ := TwoPoint.strict_dimension_bounds (ν := ν) hμ hs hK
  exact (ht.bound hlo (by linarith)).conformal (ν := ν) hμ hs hK

end UniqueCFT
