module

public import StressTensor.Native.Rational.Limit.Center
import StressTensor.Local.RotatedWindow.Bare

/-! To identify the common centering constants it suffices to run the
uncentered comparison at the zero Fourier test. The other factor is
the magnetic characteristic function of the original scaling limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedCenter

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Radial
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Affine.Rotated (Frame Labels domain)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {M : ℕ} {s : ℕ → ℕ} {R : ℕ → ℝ} {f : RealTest}

theorem finish (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (x x' : ℕ → Site)
    (F : ∀ n, Frame (s n)) (hF : ∀ n, (F n).U = householder u)
    (hp : ∀ S : Finset (Labels M), ∃ l : ℝ,
      Tendsto (fun n => ∫ σ, active ν u A M (s n) S σ * Real.cos ((z (R n)⁻¹ : ℝ) *
        rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) f) ∂ν.val.toMeasure) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, Embedding.score ν A M (s n) S σ * Real.cos ((z (R n)⁻¹ : ℝ) *
        rawMagnetization (R n)⁻¹ (fun i => σ (i-x' n)) ((mirror u).pull f))
          ∂ν.val.toMeasure) atTop (𝓝 l))
    (hm : ∀ S : Finset (Labels M), ∃ l : ℝ,
      Tendsto (fun n => ∫ σ, active ν u A M (s n) S σ * Real.cos ((z (R n)⁻¹ : ℝ) *
        rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) (0 : RealTest))
          ∂ν.val.toMeasure) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, Embedding.score ν A M (s n) S σ * Real.cos ((z (R n)⁻¹ : ℝ) *
        rawMagnetization (R n)⁻¹ (fun i => σ (i-x' n)) ((mirror u).pull (0 : RealTest)))
          ∂ν.val.toMeasure) atTop (𝓝 l)) :
    ∃ l : ℝ,
      Tendsto (fun n => ∫ σ, (F n).anchored ν (domain (householder u) 0 (s n) (2*M) M) 0
        (transform (householder u) A) σ * Real.cos ((z (R n)⁻¹ : ℝ) *
          rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) f) ∂ν.val.toMeasure) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, Affine.affineIncrement ν (s n) (M:ℝ) A σ *
        Real.cos ((z (R n)⁻¹ : ℝ) * rawMagnetization (R n)⁻¹ (fun i => σ (i-x' n))
          ((mirror u).pull f)) ∂ν.val.toMeasure) atTop (𝓝 l) := by
  have hr := hR.eventually (eventually_gt_atTop 0)
  simp only [map_zero, mul_zero, Real.cos_zero, mul_one] at hm
  exact pair u A F hF hs
    (hr.mono fun n hn => bare_cosine_local z hn hf (x n))
    (hr.mono fun n hn => bare_cosine_local z hn ((mirror u).pull_compact hf) (x' n))
    hp hm (RotatedWindow.bare_cosines h u hR hf x x')

end StressTensor.Local.RotatedCenter
end
