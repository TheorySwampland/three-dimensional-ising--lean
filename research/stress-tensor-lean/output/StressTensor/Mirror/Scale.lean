module

public import StressTensor.Mirror.Nearest
public import StressTensor.KernelScale.Polarization
public import StressTensor.Measurement.Pair.Basic

/-! A signed change of units defined from the actual exterior norms.
The factor of two is present only in the diagonal polarization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c σ ρ B κ δ : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ} {hs : IsScaleCovariant μ Δ}
    {k : Frame} {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}

namespace Frame

def amount : Frame → ℝ × ℝ → ℝ
  | .axis => Prod.snd
  | .tilted => Prod.fst

theorem contraction (k : Frame) (ℓ : ℝ × ℝ) (o : Site) (ω : SpinConfiguration) :
    contract k.matrix (latticeTensor ℓ ω o) =
      -shiftReading o (k.probe 0) ω / k.amount ℓ := by
  cases k
  · rw [matrix, Native.face, contract_single, one_mul, probe, Route.shift_Jface]
    simp [amount, latticeTensor, Route.Jface]
  rw [probe, Route.shift_J]
  exact Measurement.shear_lattice ℓ ω o

theorem reading_stress (k : Frame) (ν : CriticalState) (ℓ : ℝ × ℝ) (t : ℝ) (o : Site) :
    reading ν (Joint.stress_local ℓ t o k.matrix) =
      (-(t⁻¹ ^ 3) / k.amount ℓ) • reading ν ((k.supported 0).shift o) := by
  apply Lp.ext
  filter_upwards [reading_ae ν (Joint.stress_local ℓ t o k.matrix),
    reading_ae ν ((k.supported 0).shift o),
    Lp.coeFn_smul (-(t⁻¹ ^ 3) / k.amount ℓ) (reading ν ((k.supported 0).shift o))]
    with ω hx hy hz
  rw [hx, hz, Pi.smul_apply, hy, smul_eq_mul, Joint.stress, k.contraction, inv_pow]
  ring

def multiplier (k : Frame) (P : Native.Response hμ hs) (σ : ℝ) :=
  σ * ‖k.vector P 1‖ * (k.weight * ‖P.W Native.face‖)

def scale (k : Frame) (P : Native.Response hμ hs) (σ R : ℝ) : ℝ :=
  -(R ^ 3 * magnitude ν (k.supported 0) R) / k.multiplier P σ

private theorem cancel (u d R : ℝ) (hr : 0 < R) :
    -(R^3) / (-(R^3*u) / d) = d * u⁻¹ := by
  rw [div_div_eq_mul_div, neg_mul, neg_div_neg_eq]
  rw [mul_comm (R^3) d, mul_div_assoc, ← div_div, div_self (pow_pos hr 3).ne', one_div]

theorem pull_scale (k : Frame) (P : Native.Response hμ hs) (σ : ℝ)
    (r : Realization ν p a μ) (o : ℕ → Site) (ρ : ℝ) (j : ℕ)
    {ℓ : ℝ × ℝ} (he : k.amount ℓ = k.scale P σ (a j)⁻¹) :
    Joint.pull r j ρ (Joint.stress_local ℓ (a j) (o j) k.matrix) =
      k.multiplier P σ • ((magnitude ν (k.supported 0) (1 / a j))⁻¹ •
        Kernel.forecast r o ρ j (Kernel.lift r j (reading ν ((k.supported 0).shift (o j))))) := by
  rw [Joint.pull, reading_stress, map_smul, map_smul, he, scale,
    cancel _ _ _ (inv_pos.mpr (r.limit.1.1 j)), smul_smul, one_div]
  rfl

end Frame

def scales (P : Native.Response hμ hs) (σ R : ℝ) : ℝ × ℝ :=
  (Frame.tilted.scale P σ R, Frame.axis.scale P σ R)

theorem Frame.amount_scales (k : Frame) (P : Native.Response hμ hs) (σ R : ℝ) :
    k.amount (scales P σ R) = k.scale P σ R := by cases k <;> rfl

end StressTensor.Mirror
end
