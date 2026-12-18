module

public import StressTensor.Local.Embedding.Main
public import StressTensor.Probe.Coarse.Cover

/-! Direct coarse input for every finite exterior magnetic family.
The odd multiple can depend on the fixed physical width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Probe.Coarse
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ ω : ℝ} {m : ℕ} {q : ℝ → ℕ}

theorem fixed_multiple (h : IsMagneticCFTLimit ν z μ W Δ) (hω : ω < 1)
    (ρ : RealTest) (A : Tensor) (f : Fin m → RealTest)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ v ∈ tsupport ⇑(f i), 1/2 < ‖v‖)
    (hq : ∀ᶠ d in 𝓝[>] (0:ℝ), Odd (q d)) :
    Fixed (Affine.X ν z ρ f A) ω (boxValue (Affine.X ν z ρ f A) ω q) := by
  refine fixed_of_cover hω hi hf ho hq ?_
  filter_upwards [hq,self_mem_nhdsWithin] with δ hq' hδ M L hM hML hcover
  exact magnetic_X h hM hML (width_tendsto hq' hδ) (width_ratio hq' hδ) hδ hi hf hcover A

theorem fixed (h : IsMagneticCFTLimit ν z μ W Δ) (hω : ω < 1)
    (ρ : RealTest) (A : Tensor) (f : Fin m → RealTest)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ v ∈ tsupport ⇑(f i), 1/2 < ‖v‖) :
    ∃ F, Fixed (Affine.X ν z ρ f A) ω F :=
  ⟨_,fixed_multiple (q := fun _ => 1) h hω ρ A f hi hf ho (.of_forall fun _ => odd_one)⟩

end StressTensor.Local.Embedding
end
