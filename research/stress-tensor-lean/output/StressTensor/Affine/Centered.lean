module

public import StressTensor.Affine.Main
public import StressTensor.Experiment.Centered
public import StressTensor.Local.Embedding.Fixed
public import StressTensor.Probe.Coarse.Common

/-! Actual centered affine experiments under the four magnetic witness
conditions. Fixed relative widths, arbitrary power cutoffs and all
magnetic orders use the same exponents. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ β κ : ℝ}

theorem Uniform.centered (hu : Uniform ν β κ) (h : IsMagneticCFTLimit ν z μ R Δ) :
    Experiment.Centered ν z β κ where
  spatial := hu.spatial
  translation := hu.translation
  mass := mass_bound ν
  compare := fun ρ A f => hu.window h.1 ρ A f
  fixed := fun ρ A f => Local.Embedding.fixed h (by norm_num : (1/2:ℝ)<1) ρ A f

theorem Centered.centered (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ β κ : ℝ, Experiment.Centered ν z β κ := by
  obtain ⟨β,κ,hu⟩ := uniform ν
  exact ⟨β,κ,hu.centered h⟩

theorem centered_experiment (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ β κ : ℝ, Experiment.Centered ν z β κ := Centered.centered h

/-- The remaining magnetic tests may overlap one another. No
identification with a putative stress kernel is used to get the limit. -/
theorem Uniform.common_limit (hu : Uniform ν β κ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ρ : RealTest) (A : Tensor) {m : ℕ} (f : Fin m → RealTest)
    (hi : ∀ p ∈ tsupport ⇑ρ, ‖p‖ < 1/8) (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ y ∈ tsupport ⇑(f i), 1/2 < ‖y‖) :
    ∃ L : ℝ, ∀ ω : ℝ, 0 < ω → ω < 1 → CoarseLimit (X ν z ρ f A) ω L ∧
      ∀ c : ℝ, 0 < c →
        Tendsto (fun v : ℝ × ℝ =>
          X ν z ρ f A v.2 (Unit.oddWidth (v.1*v.2)) (c*v.1^(-ω)))
          ((𝓝[>] 0).curry atTop) (𝓝 L) := by
  have hx := hu.window h.1 ρ A f hi hf ho
  obtain ⟨F,hF⟩ := Local.Embedding.fixed h (by norm_num : (1/2:ℝ)<1) ρ A f hi hf ho
  obtain ⟨L,_,hl⟩ := hF.exists_common (by norm_num) (by norm_num)
    hx hu.spatial hu.translation
  exact ⟨L,hl⟩

end StressTensor.Affine
end
