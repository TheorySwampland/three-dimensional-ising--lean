module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Test
public import StressTensor.IsingIII.FieldIdentity.Detection
public import StressTensor.IsingIII.RealTime.Reflection

/-! Physical vacuum readings after undoing the two lower-index Wick
phases. These numbers are defined before constructing a radial state. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.OPE.Buffered
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

def observation (b : FieldIdentity.Points R) : Observation :=
  fun {_} i j Y => conj (RealTime.phase i j) *
    ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0), b i j⟫_ℂ

theorem observation_apply (b : FieldIdentity.Points R) (i j : Fin 3)
    {n : ℕ} (Y : Config 2 n) :
    observation h b i j Y = conj (RealTime.phase i j) *
      ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0), b i j⟫_ℂ := rfl

theorem detects_iff_observation {b t : FieldIdentity.Points R} {c : ℂ} :
    FieldIdentity.Detects h b t c ↔
      ∀ n, ∀ Y ∈ box n, ∀ i j, observation h b i j Y = c * observation h t i j Y := by
  constructor
  · intro he n Y hY i j
    rw [observation_apply, observation_apply, he i j n Y hY, mul_left_comm]
  intro he i j n Y hY
  have hn : conj (RealTime.phase i j) ≠ 0 := by
    intro hz
    have heq := congrArg norm hz
    simp only [Complex.norm_conj, RealTime.phase_norm, norm_zero] at heq
    exact one_ne_zero heq
  apply mul_left_cancel₀ hn
  rw [mul_left_comm _ c]
  exact he n Y hY i j

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
