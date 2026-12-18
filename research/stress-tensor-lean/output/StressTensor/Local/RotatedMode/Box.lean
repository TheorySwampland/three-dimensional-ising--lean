module

public import StressTensor.Local.RotatedMode.Main
public import StressTensor.Local.Physical

/-! Reflecting the test or the matrix gives the same variation when
the cutoff is one throughout the respective observed support. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedMode

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling UniqueCFT.Radial
open StressTensor.Primary.Rotation (field_ward)
open StressTensor.Local.Fourier (field)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {M N : ℕ} {φ : RealTest}

theorem pull_twice (u : Point 2) (φ : RealTest) : (mirror u).pull ((mirror u).pull φ) = φ := by
  ext x
  rw [Rigid.pull_apply, Rigid.pull_apply, mirror_twice]

theorem box_change (A : Tensor) (hM : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)})
    (hN : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (N : ℝ)}) :
    wardTest 0 (field M A) φ = wardTest 0 (field N A) φ := by
  ext x
  have he := (field_ward hM A 0 x).trans (field_ward hN A 0 x).symm
  simpa only [zero_smul, add_zero] using he

theorem pairing_boxes (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (hM : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)})
    (hN : tsupport ((mirror u).pull φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (N : ℝ)}) :
    Fourier.pairing μ φ (wardTest 0 (field M A) φ) =
      Fourier.pairing μ ((mirror u).pull φ) (wardTest 0 (field N (transform (householder u) A))
        ((mirror u).pull φ)) := by
  rw [pairing_eq h u A hM, box_change _ (pulled_support u hM) hN]

theorem reflected_pairing (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (hM : tsupport ((mirror u).pull φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    Fourier.pairing μ ((mirror u).pull φ) (wardTest 0 (field M A) ((mirror u).pull φ)) =
      Fourier.pairing μ φ (wardTest 0 (field (2 * M) (transform (householder u) A)) φ) := by
  simpa only [pull_twice] using pairing_eq h u A hM

theorem reflected_box (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (hM : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖(mirror u).motion x‖ < (M : ℝ)}) :
    Fourier.pairing μ ((mirror u).pull φ) (wardTest 0 (field M A) ((mirror u).pull φ)) =
      Fourier.pairing μ φ (wardTest 0 (field (2 * M) (transform (householder u) A)) φ) := by
  apply reflected_pairing h u A
  rw [show ⇑((mirror u).pull φ) = ⇑φ ∘ ⇑(mirror u).motion from
    funext ((mirror u).pull_apply φ), tsupport_comp_eq_preimage]
  intro x hx
  have hh : ‖(mirror u).motion ((mirror u).motion x)‖ < (M : ℝ) := hM hx
  rwa [mirror_twice] at hh

/-- Explicit limit, including a constant amplitude gain and arbitrary phase. -/
def value (μ : FieldLaw) (M : ℕ) (A : Tensor) (γ a : ℝ) (φ : RealTest) : ℝ :=
  Real.cos a * (-Real.exp (-‖φ.toLp 2 volume‖^2/2) *
    Fourier.pairing μ φ (wardTest 0 (field M A) φ + γ • φ))

theorem full_gain_limit (h : IsMagneticCFTLimit ν z μ W Δ) (A : Tensor) (γ a : ℝ)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    Tendsto (fun s => mode (model ν M s) (tangent ν M A γ s) a (Fourier.sample s M φ)) atTop
      (𝓝 (value μ M A γ a φ)) :=
  ((Fourier.cos_gain_limit h A γ hφ).const_mul (Real.cos a)).congr fun s =>
    (mode_affine ν M s A γ a (Fourier.sample s M φ)).symm

theorem reflected_gain_limit (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (γ a : ℝ) (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    Tendsto (fun s => mode (model ν (2*M) s)
      (tangent ν (2*M) (transform (householder u) A) γ s) a
        (Fourier.sample s (2*M) ((mirror u).pull φ))) atTop (𝓝 (value μ M A γ a φ)) := by
  have he : value μ M A γ a φ =
      value μ (2*M) (transform (householder u) A) γ a ((mirror u).pull φ) := by
    rw [value, value, pulled_norm, pairing_gain_eq h u A γ hφ]
  rw [he]
  exact full_gain_limit h _ γ a (pulled_support u hφ)

end StressTensor.Local.RotatedMode
end
