module

public import StressTensor.Local.Bare
public import StressTensor.Affine.Comparison
import NonzeroQFT.Magnetization
import Mathlib.Tactic.Linarith

/-! Every cropped affine score is spin-even. The sine term vanishes
at each positive mesh before either limiting operation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open StressTensor.Affine
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)

variable {R : ℝ} {f : RealTest}

theorem reversal (hR : 0 < R) (f : RealTest) (σ : SpinConfiguration) :
    rawMagnetization R⁻¹ (fun i => !σ i) f = -rawMagnetization R⁻¹ σ f := by
  have he (τ : SpinConfiguration) : rawMagnetization R⁻¹ τ f =
      ∑' x, (R⁻¹)^3 * spinValue τ x * f (latticePoint R⁻¹ x) :=
    rawMagnetization_apply_eq_tsum (inv_pos.mpr hR) τ f
  simp only [he, flip_spin, mul_neg, neg_mul, tsum_neg]

theorem sine_zero (ν : CriticalState) (z : ℝ → NormalizationFactor) (hR : 0 < R)
    (hf : HasCompactSupport (f : _ → ℝ)) {F : SpinConfiguration → ℝ} {D : Finset Site}
    (hF : SpinLocal D F) (he : ∀ σ, F (fun i => !σ i) = F σ) :
    (∫ σ, F σ * Real.sin ((z R⁻¹ : ℝ) * rawMagnetization R⁻¹ σ f) ∂ν.val.toMeasure) = 0 := by
  obtain ⟨_,hG⟩ := wave_local z hR hf Real.sin
  have ht := (hF.product hG).integral_reversal ν
  simp only [he, reversal hR, mul_neg, Real.sin_neg, integral_neg] at ht
  exact neg_eq_self.mp ht

theorem sine_cut (ν : CriticalState) (z : ℝ → NormalizationFactor) (ρ : RealTest)
    (A : Tensor) (hR : 0 < R) (s : ℕ) (M : ℝ) (hf : HasCompactSupport (f : _ → ℝ)) :
    cut ν ρ A (fun σ => Real.sin ((z R⁻¹ : ℝ) * rawMagnetization R⁻¹ σ f)) R s M = 0 := by
  unfold cut probe
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  unfold cropped
  exact mul_eq_zero_of_right _ (sine_zero ν z hR hf (anchored_local _ _ _ _ _)
    (cell_flip _ _ _ _ _ _))

end StressTensor.Local
end
