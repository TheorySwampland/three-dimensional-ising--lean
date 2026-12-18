module

public import StressTensor.Local.RotatedMode.Box
public import StressTensor.Local.Rotated.Sample
public import StressTensor.Primary.Rotation.Projection

/-! Equality of full Fourier limits on the original and rotated grids.
Zero extension of the reflected sample is exact at each positive width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedMode

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial
open StressTensor.Local.Rotated (inner inner_subset embed_sample)
open StressTensor.Affine (prior signal strength velocity)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {M : ℕ} {φ : RealTest}

theorem sample_gain_limit (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (γ a : ℝ) (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    Tendsto (fun s : ℕ =>
      let D := inner u M s
      mode (reportLaw (prior ν D) (signal D (strength ν s)))
        (Affine.score ν D (strength ν s) (velocity (transform (householder u) A) 0)
          (fun _ => γ)) a (Support.sample s D ((mirror u).pull φ)))
      atTop (𝓝 (value μ M A γ a φ)) := by
  refine (reflected_gain_limit h u A γ a hφ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have he := Primary.Rotation.extend (inner_subset u s M) ν (strength ν s)
    (velocity (transform (householder u) A) 0) (fun _ => γ)
    (Support.sample s (inner u M s) ((mirror u).pull φ)) a
  rw [embed_sample u hs hφ] at he
  exact he.symm

theorem sample_limit (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (a : ℝ) (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    ∃ l : ℝ, Tendsto (fun s => mode (model ν M s) (tangent ν M A 0 s)
      a (Fourier.sample s M φ)) atTop (𝓝 l) ∧
      Tendsto (fun s : ℕ =>
        let D := inner u M s
        mode (reportLaw (prior ν D) (signal D (strength ν s)))
          (Affine.score ν D (strength ν s) (velocity (transform (householder u) A) 0) 0)
          a (Support.sample s D ((mirror u).pull φ))) atTop (𝓝 l) :=
  ⟨value μ M A 0 a φ, full_gain_limit h A 0 a hφ, sample_gain_limit h u A 0 a hφ⟩

end StressTensor.Local.RotatedMode
end
