module

public import StressTensor.Experiment.Perturb.Cost
public import StressTensor.Agreement.Sum
import Mathlib.Tactic.Ring

/-! Separate the two changes within each original spin expectation:
a magnetic product error times the new coefficient, and a coefficient
error times the original product. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Perturb

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound)
open UniqueCFT.Mixing (shiftReading)
open UniqueCFT.Report.Response.Block (slope)
open StressTensor.Contact (physicalBox mem_physicalBox)
open StressTensor.Unit (magnetic)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {m : ℕ} {h R M B C D a : ℝ} {A : Tensor} {s : ℕ}
    {f : Fin m → RealTest} {ρ : RealTest} {d : Point 2}

theorem pair_change {Γ : Measure SpinConfiguration} {F U V : SpinConfiguration → ℝ}
    (hF : L2Bound Γ F C) (hV : L2Bound Γ V B)
    (hU : MemLp U 2 Γ) (hD : L2Bound Γ (fun σ => U σ - V σ) D) (b c : ℝ) :
    |b * (∫ σ, F σ * U σ ∂Γ) - c * (∫ σ, F σ * V σ ∂Γ)| ≤
      C * (|b| * D + |b-c| * B) := by
  have hi : Integrable (fun σ => F σ * U σ) Γ := hF.memLp.integrable_mul hU
  have hj : Integrable (fun σ => F σ * V σ) Γ := hF.memLp.integrable_mul hV.memLp
  have he : (∫ σ, F σ * (U σ - V σ) ∂Γ) =
      (∫ σ, F σ * U σ ∂Γ) - (∫ σ, F σ * V σ ∂Γ) := by
    simp_rw [mul_sub, integral_sub hi hj]
  rw [show b * (∫ σ, F σ * U σ ∂Γ) - c * (∫ σ, F σ * V σ ∂Γ) =
    b * (∫ σ, F σ * (U σ - V σ) ∂Γ) + (b-c) * (∫ σ, F σ * V σ ∂Γ) by rw [he]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (pair_bound hF hD) (abs_nonneg b))
    (mul_le_mul_of_nonneg_left (pair_bound hF hV) (abs_nonneg (b-c)))).trans_eq ?_
  ring

theorem raw_sum (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (A : Tensor) (f : Fin m → RealTest) (s : ℕ) (M : ℝ) (ha : 0 < a)
    (hs : ∀ x, R < ‖x‖ → ρ x = 0) :
    raw ν z (fun x => ρ x • A) f s M a =
      ∑ o ∈ physicalBox R a, ρ (latticePoint a o) *
        ∫ σ, shiftReading o (Affine.fixed ν s M A) σ * magnetic z f a⁻¹ σ ∂ν.val.toMeasure := by
  simp only [raw, Affine.fixed_smul, shiftReading, Pi.smul_apply, smul_eq_mul,
    mul_assoc, integral_const_mul]
  apply tsum_eq_sum
  intro o ho
  rw [hs _ (lt_of_not_ge fun h => ho (mem_physicalBox ha h)), zero_mul]

def allowance (ν : CriticalState) (z : ℝ → NormalizationFactor) (ρ : RealTest)
    (f : Fin m → RealTest) (d : Point 2) (B a : ℝ) : ℝ :=
  ‖ρ.toBoundedContinuousFunction‖ * error ν z f d a + (slope ρ : ℝ) * ‖d‖ * B

theorem allowance_nonneg (hB : 0 ≤ B) : 0 ≤ allowance ν z ρ f d B a := by
  unfold allowance error
  positivity

theorem allowance_tendsto (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (hf : IsCompactFamily f)
    {d : ℝ → Point 2} (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) (ρ : RealTest) (B : ℝ) :
    Tendsto (fun a => allowance ν z ρ f (d a) B a) (𝓝[>] 0) (𝓝 0) := by
  simpa only [allowance, norm_zero, mul_zero, zero_mul, add_zero] using
    ((error_tendsto hl hf hd).const_mul ‖ρ.toBoundedContinuousFunction‖).add
      ((hd.norm.const_mul (slope ρ : ℝ)).mul_const B)

theorem cell_change (ha : 0 < a) (x d : Point 2) (ρ : RealTest)
    {F : SpinConfiguration → ℝ} (hF : L2Bound ν.val.toMeasure F C)
    (hV : L2Bound ν.val.toMeasure (magnetic z f a⁻¹) B) :
    |shift d ρ x * (∫ σ, F σ * magnetic z (fun i => shift d (f i)) a⁻¹ σ ∂ν.val.toMeasure) -
      ρ x * (∫ σ, F σ * magnetic z f a⁻¹ σ ∂ν.val.toMeasure)| ≤
      C * allowance ν z ρ f d B a := by
  have he := error_bound ν z f d ha
  refine (pair_change hF hV (magnetic_memLp ν z _ ha) he _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right ?_ he.nonneg)
    (mul_le_mul_of_nonneg_right (shift_difference ρ x d) hV.nonneg)) hF.nonneg
  rw [shift_apply]
  exact ρ.toBoundedContinuousFunction.norm_coe_le_norm _

end StressTensor.Experiment.Perturb
end
