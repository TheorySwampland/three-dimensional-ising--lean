module

public import StressTensor.IsingIII.QuarterTurn.Box
public import StressTensor.IsingIII.QuarterTurn.Operator
public import StressTensor.IsingIII.DoubleCone.Implementation
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Point.Main

/-! The quarter turn of an exterior probe and the resulting pairing
identity. Both statements hold on the same open box for all contractions.
No action of the conformal group on a candidate field enters the proof. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered
open StressTensor.IsingIII.RadialSpin.Intrinsic
open StressTensor.IsingIII.DoubleCone (Vh Vh_vector k)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable {a : ℕ → ℝ} (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {u : Sphere (Probe.law μ p)} {ξ : GNS.space R} {n : ℕ} {Y : Config 2 n} {r : ℝ}

include h

/-- The physical image of the exterior vector belongs to the domain
of the quarter turn, with its exact reflected magnetic value. -/
theorem turn_exterior (hY : Y ∈ RadialSpin.Intrinsic.box n) (hr : 0 < r) (hr' : r ≤ 1) :
    E R (toPhysical h p ha (embed (exterior h p ha (fun i => r⁻¹ • Y i))))
      (Vh h (Magnetic.vector h (fun i => Wick.timeMirror.motion (r⁻¹ • Y i)))) := by
  have hk : Magnetic.Ordered (fun i => k (Kelvin.inv (r⁻¹ • Y i))) :=
    box_kj_time hY hr hr'
  have hx : Magnetic.Ordered (fun i => Wick.timeMirror.motion (r⁻¹ • Y i)) :=
    box_timeMirror hY hr
  rw [toPhysical_exterior h p ha (scaled_injective hY hr) (scaled_outside hY hr hr') hk,
    Vh_vector h hx (reflected_ordered hY hr hr'), Complex.coe_smul]
  exact box_vector h hY hr hr'

/-- Pairing against a rotated local vector is read by a reflected
magnetic word in the original GNS space. -/
theorem pairing_exterior (hgraph : E R (Vh h ξ) (toPhysical h p ha u))
    (hY : Y ∈ RadialSpin.Intrinsic.box n) (hr : 0 < r) (hr' : r ≤ 1) :
    ⟪embed (exterior h p ha (fun i => r⁻¹ • Y i)), u⟫_ℂ =
      ⟪Magnetic.vector h (fun i => Wick.timeMirror.motion (r⁻¹ • Y i)), ξ⟫_ℂ :=
  pairing (Vh h) (toPhysical h p ha) (turn_exterior h p ha hY hr hr') hgraph

theorem pairing_exterior_one (hgraph : E R (Vh h ξ) (toPhysical h p ha u))
    (hY : Y ∈ RadialSpin.Intrinsic.box n) :
    ⟪embed (exterior h p ha Y), u⟫_ℂ =
      ⟪Magnetic.vector h (fun i => Wick.timeMirror.motion (Y i)), ξ⟫_ℂ := by
  simpa only [inv_one, one_smul] using
    pairing_exterior h p ha hgraph hY zero_lt_one le_rfl

end StressTensor.IsingIII.QuarterTurn
end
