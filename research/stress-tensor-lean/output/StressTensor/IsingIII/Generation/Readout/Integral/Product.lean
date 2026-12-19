module

public import StressTensor.IsingIII.EvenPair.Basic
public import StressTensor.IsingIII.RealTime.Chain.Product

/-! Two successive graph multiplications on the initial plane are
ordinary multiplication of the two real readings almost everywhere.
The endpoint formula does not require a bounded plane field. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Readout.Integral

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open StressTensor.IsingIII.RealTime
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {f g : Radial.Ambient (Probe.law μ p)} {x y : GNS.space R}

/-- The product of two vacuum graph steps on the time-zero plane. -/
theorem pair_ae
    (hx : Plane.Product g (M.identification hμ (GNS.vacuum R)) (M.identification hμ x))
    (hy : Plane.Product f (M.identification hμ x) (M.identification hμ y)) :
    M.receiveIso hμ 0 y =ᵐ[(Probe.law μ p).toMeasure] fun ω => ((f ω * g ω : ℝ) : ℂ) := by
  rw [M.receiveIso_apply, RealTime.shift_zero]
  have hv : (M.identification hμ (GNS.vacuum R)).val =ᵐ[(Probe.law μ p).toMeasure]
      fun _ => (1 : ℂ) := by
    rw [M.identification_vacuum]
    exact Entropy.Planar.vacuum_ae _ _
  filter_upwards [hx, hy, hv] with ω h₁ h₂ h₀
  change (M.identification hμ x).val ω = g ω • (M.identification hμ (GNS.vacuum R)).val ω at h₁
  change (M.identification hμ y).val ω = f ω • (M.identification hμ x).val ω at h₂
  simp only [h₂, h₁, h₀, Complex.real_smul, mul_one, Complex.ofReal_mul]

/-- The segment ending at the common plane reads the actual product,
even when the two magnetic windows overlap. -/
theorem segment_pair {U : Radial.Ambient (Probe.law μ p)}
    (hU : Joint.Capped (μ := Probe.law μ p) U) (l : ℝ)
    (hx : Plane.Product g (M.identification hμ (GNS.vacuum R)) (M.identification hμ x))
    (hy : Plane.Product f (M.identification hμ x) (M.identification hμ y)) :
    ⟪GNS.vacuum R, segment M hμ hU l 0 y⟫_ℂ =
      ((∫ ω, U ω * f ω * g ω ∂(Probe.law μ p).toMeasure : ℝ) : ℂ) := by
  rw [segment_integral, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Chain.receive_vacuum M hμ l, pair_ae M hμ hx hy] with ω h₀ h₂
  simp only [h₀, h₂, map_one, one_mul, Complex.ofReal_mul, mul_assoc]

end StressTensor.IsingIII.Generation.Readout.Integral
end
