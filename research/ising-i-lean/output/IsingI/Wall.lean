module

public import IsingI.Wall.Continuity
import IsingI.Magnetic

/-!
# The wired one-arm estimate

A bounded field on one plane suffices because its six translated and
reflected copies give the box boundary field. The homogeneous-field
inequality starts each depth search, and the compensated mixed pressure
bounds the number of layers between successive levels.
-/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open scoped Topology

/-- The wired arm reaches successive dyadic levels within their respective
bubble-adjusted widths. -/
theorem wiredLayerBound (ν : CriticalState) : WiredLayerBound ν :=
  Wall.layer_bound_of_small_field ν (Magnetic.small_field ν)

/-- Equation (12), valid at every dyadic level with the accumulated cost. -/
theorem wiredTimeBound (ν : CriticalState) : WiredTimeBound ν :=
  (wiredLayerBound ν).timeBound

/-- Equation (13), with the estimate at the record radius itself. -/
theorem wiredRecordBound (ν : CriticalState) {δ : ℝ} (hδ : 0 < δ) :
    WiredRecordBound ν δ :=
  (wiredLayerBound ν).recordBound hδ

/-- The limiting plus magnetization vanishes at the critical coupling. -/
theorem plusMagnetization_zero : plusMagnetizationLimit criticalBeta = 0 := by
  obtain ⟨ν⟩ := criticalState_nonempty
  exact Wall.plus_zero_of_small_field ν (Magnetic.small_field ν)

/-- The critical plus-boundary magnetization tends to zero along the
entire sequence of integer radii. -/
theorem wiredArm_tendsto_zero : Tendsto wiredArm atTop (𝓝 0) := by
  obtain ⟨ν⟩ := criticalState_nonempty
  exact Wall.tendsto_zero_of_small_field ν (Magnetic.small_field ν)

end IsingI
end
