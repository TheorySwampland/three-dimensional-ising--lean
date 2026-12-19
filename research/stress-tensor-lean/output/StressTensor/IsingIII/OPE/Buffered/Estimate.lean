module

public import StressTensor.IsingIII.OPE.Buffered.Boundary
public import StressTensor.IsingIII.OPE.Buffered.Reading
public import StressTensor.IsingIII.OPE.Buffered.Test
import StressTensor.KernelScale.Rectangles
import UniqueCFT.Analysis.Multiplicative
import Mathlib.Tactic.Linarith

/-! With a fixed positive lower bound on the gap, the full-separation
error tends to zero in exterior L∞. Every exterior L¹ test can be
chosen after fixing the distance and the two directions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open KernelScale (space)
open Joint
open UniqueCFT.Coupling (localField)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C d ρ ε : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)
    {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- A threshold uniform in all centers, directions, and exterior radii
at least d. The stress can be evaluated on any shell up to that radius. -/
theorem uniform_projection_error (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (x e f : Point 2), radius e = 1 → radius f = 1 →
      ∀ ρ : ℝ, d ≤ ρ → ∀ t : ℝ, 0 < t → t ≤ ρ →
        ∀ᵐ ω ∂(Probe.law μ p).toMeasure,
          |(space (Probe.law μ p) (exterior x ρ)).starProjection
            (remainder D.data Δ C t x e f r) ω| ≤ ε := by
  have hhalf : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [inv_mul_eq_div] using
      UniqueCFT.tendsto_pos_mul_zero (inv_pos.mpr (show (0 : ℝ) < 2 from zero_lt_two))
  have h₈ : (0 : ℝ) < 8 := by norm_num
  filter_upwards [hhalf.eventually (boundary_bound D hℓ hT hd (mul_pos hε h₈))]
    with r hr x e f he hf ρ hρ t ht hle
  rw [project_remainder D.coherent Δ C x e f r ht hle]
  filter_upwards [hr x e f he hf ρ hρ, Lp.coeFn_smul (8 : ℝ)⁻¹
    (shellError D.data Δ (-(3 * Δ) / (Real.pi * C)) ρ x e f (r / 2))] with ω hb heq
  rw [heq, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, abs_div, abs_of_pos h₈, div_le_iff₀ h₈]
  exact hb

/-- Conditional expectation with respect to the full exterior record.
The norm is taken after projection, before choosing any exterior test. -/
theorem uniform_conditional (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (x e f : Point 2), radius e = 1 → radius f = 1 →
      ∀ ρ : ℝ, d ≤ ρ → ∀ t : ℝ, 0 < t → t ≤ ρ →
        eLpNorm ((Probe.law μ p).toMeasure[⇑(remainder D.data Δ C t x e f r) |
          localField (exterior x ρ)]) ⊤ (Probe.law μ p).toMeasure < ENNReal.ofReal ε := by
  filter_upwards [uniform_projection_error D hℓ hT hd (half_pos hε)]
    with r hr x e f he hf ρ hρ t ht hle
  have hp := KernelScale.projection_condExp (μ := Probe.law μ p) (U := exterior x ρ)
    (remainder D.data Δ C t x e f r)
  rw [← eLpNorm_congr_ae hp, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  simpa only [Real.norm_eq_abs] using hr x e f he hf ρ hρ t ht hle

/-- The same error bound for every complex integrable exterior reading.
There is no bound on the second moment of the test. -/
theorem uniform_test (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (x e f : Point 2), radius e = 1 → radius f = 1 →
      ∀ ρ : ℝ, d ≤ ρ → ∀ t : ℝ, 0 < t → t ≤ ρ →
      ∀ G : TemperedField → ℂ,
        AEStronglyMeasurable[localField (exterior x ρ)] G (Probe.law μ p).toMeasure →
        Integrable G (Probe.law μ p).toMeasure →
        Integrable (fun ω => (remainder D.data Δ C t x e f r ω : ℂ) * G ω)
          (Probe.law μ p).toMeasure ∧
        ‖∫ ω, (remainder D.data Δ C t x e f r ω : ℂ) * G ω ∂(Probe.law μ p).toMeasure‖ ≤
          ε * ∫ ω, ‖G ω‖ ∂(Probe.law μ p).toMeasure := by
  filter_upwards [self_mem_nhdsWithin, uniform_projection_error D hℓ hT hd hε]
    with r hr hb x e f he hf ρ hρ t ht hle
  exact test_bound (remainder_capped D.coherent Δ C x e f ht hr) hε.le
    (hb x e f he hf ρ hρ t ht hle)

end StressTensor.IsingIII.OPE.Buffered
end
