module

public import StressTensor.Local.Rotated.Report
public import StressTensor.Native.Rational.Limit.Finish

/-! A single centered increment with a commensurable reflected
orientation and the ordinary increment with the reflected magnetic
test have the same limit. Only the limiting physical positions are
related by the reflection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Rotated

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Radial
open StressTensor.Affine.Rotated (Frame domain)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {M L : ℕ} {s : ℕ → ℕ} {R : ℕ → ℝ}
    {x x' : ℕ → Site} {y : Point 2} {f : RealTest}

theorem cosine_limit (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (hM : 0 < M) (hML : 2*M < L)
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n:ℝ)/R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y))
    (hx' : Tendsto (fun n => latticePoint (R n)⁻¹ (x' n)) atTop (𝓝 ((householder u).mulVec y)))
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*((2*M:ℕ):ℝ) < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    (hf' : tsupport ((mirror u).pull f : Point 2 → ℝ) ⊆ {v |
      δ*((2*M:ℕ):ℝ) < ‖v-(householder u).mulVec y‖ ∧ ‖v-(householder u).mulVec y‖ < δ*L})
    (F : ∀ n, Frame (s n)) (hF : ∀ n, (F n).U = householder u) :
    ∃ l : ℝ,
      Tendsto (fun n => ∫ σ, (F n).anchored ν (domain (householder u) 0 (s n) (2*M) M) 0
        (transform (householder u) A) σ * Real.cos ((z (R n)⁻¹:ℝ) *
          rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) f) ∂ν.val.toMeasure) atTop (𝓝 l) ∧
      Tendsto (fun n => ∫ σ, Affine.affineIncrement ν (s n) (M:ℝ) A σ *
        Real.cos ((z (R n)⁻¹:ℝ) * rawMagnetization (R n)⁻¹ (fun i => σ (i-x' n))
          ((mirror u).pull f)) ∂ν.val.toMeasure) atTop (𝓝 l) := by
  have hc : HasCompactSupport (f : Point 2 → ℝ) :=
    (isCompact_closedBall y (δ*L)).of_isClosed_subset (isClosed_tsupport _)
      (fun _ hv => Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hf hv).2.le))
  exact RotatedCenter.finish h u A hR hs hc x x' F hF
    (shared h u A hM hML hR hs hratio hδ hx hx' hf hf')
    (shared h u A hM hML hR hs hratio hδ hx hx' (f := 0) (by simp) (by simp))

end StressTensor.Local.Rotated
end
