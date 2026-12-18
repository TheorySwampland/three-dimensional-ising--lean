module

public import StressTensor.Native.Cut.Family

/-! A unit window in the same normalization as the physical experiment.
The fine-grid scalar input is exactly the bounded cosine limit. Only
symmetric traceless polarizations require rational comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

open StressTensor.Native.Fourier
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {z : ℝ → NormalizationFactor} {W : WightmanFamily 2} {η : FieldLaw}
    {β κ : ℝ}

/-- Reflection residuals of the bounded scalar experiments. -/
def MirrorLimit (ν : CriticalState) (z : ℝ → NormalizationFactor) : Prop :=
  ∀ (d : ℕ → Stage) (l : ℕ → Values),
    Tendsto (fun j => (d j).δ) atTop (𝓝[>] 0) →
    (∀ j, (d j).δ^(-(1/2:ℝ)) < (d j).M) →
    (∀ j, ∃ L : ℕ, (d j).M = (L : ℝ)) →
    (∀ j, (d j).Moments ν z (Bump.φ 1) (l j)) → Mirrors l

theorem unit_pair (hlim : IsMagneticCFTLimit ν z μ W Δ)
    (hl : IsFullScalingLimit ν p η) (hμ : IsSubsequentialScalingLimit ν p a η)
    (hcf : IsConformalField η Δ) (hc : Experiment.Centered ν z β κ)
    (hu : ∀ A, ∃ κ' : ℝ, 0 < κ' ∧ BoundedCut ν (Bump.φ 1) A κ')
    (h : ∀ d : Stage, (∃ L : ℕ, d.M = (L : ℝ)) → Cosines d ν z (Bump.φ 1))
    (hr : MirrorLimit ν z) :
    ∃ Q : Shape hμ, Lower.Radial.UnitPair (Lower.Magnetic.of_tangent hμ hcf) Q
      (Experiment.reading ν z) (Joint.probeScale μ p) := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have ht : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨d,hδ,hM,hI⟩ := stages hp ht
  choose l hL using fun j => (h (d j) (hI j)).moments
  exact exists_unit_pair hlim hl hμ hcf hc hu hp ht hδ hM hL (hr d l hδ hM hI hL)

end StressTensor.Native.Cut
end
