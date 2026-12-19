module

public import StressTensor.IsingIII.RadialSpin.Odd.Basic

/-! Three readings on one field law, with the first reading bounded. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {U F : Ambient μ}

/-- A bounded insertion tested against two arbitrary real L² readings. -/
def bind (U F G : Ambient μ) : ℝ := ⟪Joint.Probe.packet (μ := μ) U F, G⟫

theorem bind_integral (hU : Bounded U) (F G : Ambient μ) :
    bind U F G = ∫ ω, U ω * F ω * G ω ∂μ.toMeasure := by
  rw [bind, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Joint.Probe.packet_ae (μ := μ) (F := U) hU F] with ω hω
  rw [Real.inner_apply, hω]

theorem bind_swap (hU : Bounded U) (F G : Ambient μ) :
    bind U F G = bind U G F := by
  rw [bind_integral hU, bind_integral hU]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_right_comm _ _ _)

theorem bind_inner (hU : Bounded U) (hF : Bounded F) (G : Ambient μ) :
    bind U F G = ⟪U, Joint.Probe.packet (μ := μ) F G⟫ := by
  rw [bind_integral hU, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Joint.Probe.packet_ae (μ := μ) (F := F) hF G] with ω hω
  rw [Real.inner_apply, hω, mul_assoc]

end StressTensor.IsingIII.RadialSpin.Odd
end
