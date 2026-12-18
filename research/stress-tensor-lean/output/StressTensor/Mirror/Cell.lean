module

public import StressTensor.Mirror.Basis
public import StressTensor.Unit.Compact

/-! A common strictly improved exponent for arbitrary affine inputs on
the actual lattice. Their supports need only escape to large scales. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ}
    {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}

theorem channel_norm (ν : CriticalState) (j : Unit.Channel) (t : ℝ) :
    ‖forecast ν j.support t‖ = magnitude ν (j.frame.supported 0) t := by
  cases j <;> rfl

theorem cell_fit (hcf : IsConformalField μ Δ) {P : Native.Response hμ hcf.1}
    (hsim : Shear.Simple hμ hcf.1) (hn : P.W Native.face ≠ 0)
    (hf : IsFullScalingLimit ν p μ) (hv : Joint.MagneticFamily ν p μ z V)
    (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : c ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (j : Unit.Channel) (A : Unit.Cell),
      Tendsto A.radius atTop atTop → (∀ᶠ S in atTop, Character j.frame (A.value S)) →
      A.MirrorFit ν j δ := by
  obtain ⟨B, κ, d, hb, hl⟩ := common_block hcf hsim hn hf hv hfu hc
  refine ⟨d/2, half_pos hb.gain, ?_⟩
  intro j A hr ha
  obtain ⟨hl', hy⟩ := hl j.frame
  apply Unit.Cell.MirrorFit.of_compact hb hr ha _ hl'
  simpa only [channel_norm] using hy

end StressTensor.Mirror
end
