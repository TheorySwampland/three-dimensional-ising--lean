module

public import StressTensor.Kernel.Shape
public import StressTensor.Native.Fourier.Build
public import StressTensor.Native.Rational.Main

/-! Test the defects of four tensor symmetries on the Fourier probes.
The rational family of reflections suffices, since the limiting exterior
functional is continuous on the entire outer space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Native StressTensor.Native.Fourier
open scoped Topology

structure ShapeSymmetry (l : ℕ → Values) : Prop where
  even : ∀ A f, Tendsto (fun j => l j A true f) atTop (𝓝 0)
  symmetric : ∀ A b f, Tendsto (fun j => l j A.transpose b f - l j A b f) atTop (𝓝 0)
  trace : ∀ b f, Tendsto (fun j => l j 1 b f) atTop (𝓝 0)
  mirror : ∀ z : Site, Odd (∑ d, (z d)^2) → ∀ A b f,
    Tendsto (fun j => l j (transform (householder (latticePoint 1 z)) A) b f -
      l j A b (reflected (latticePoint 1 z) f)) atTop (𝓝 0)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {l : ℕ → Values} {s : ℕ → ℕ} {L : Values}

theorem ShapeSymmetry.limit (h : ShapeSymmetry l) (hs : Tendsto s atTop atTop)
    (hf : ∀ A b f, Tendsto (fun j => l (s j) A b f) atTop (𝓝 (L A b f))) :
    Symmetry L ∧ ∀ z : Site, Odd (∑ d, (z d)^2) → Equivariant L (latticePoint 1 z) := by
  refine ⟨⟨fun A f => tendsto_nhds_unique (hf A true f) ((h.even A f).comp hs),
    fun A b f => ?_, fun b f => tendsto_nhds_unique (hf 1 b f) ((h.trace b f).comp hs)⟩, ?_⟩
  · exact sub_eq_zero.mp (tendsto_nhds_unique ((hf _ _ _).sub (hf _ _ _))
      ((h.symmetric A b f).comp hs))
  · intro z hz A b f
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hf _ _ _).sub (hf _ _ _))
      ((h.mirror z hz A b f).comp hs))

theorem extract_shape (hμ : IsSubsequentialScalingLimit ν p a μ)
    (E : ℕ → ExteriorForm μ) (hE : ∀ i, Matches (E i) (l i))
    (hb : ∀ A, ∃ C : ℝ, ∀ᶠ j in atTop, ‖(E j).eval A‖ ≤ C)
    (hsym : ShapeSymmetry l) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ F : Shape hμ,
      ∀ A G, Tendsto (fun j => (E (s j)).eval A G) atTop (𝓝 (F.eval A G)) := by
  obtain ⟨s, hs, F, hf⟩ := extract_exterior E hb
  let L : Values := fun A b f => F.eval A (probe μ b f)
  have he : Matches F L := fun _ _ _ => rfl
  have hl (A b f) : Tendsto (fun j => l (s j) A b f) atTop (𝓝 (L A b f)) :=
    (hf A (probe μ b f)).congr fun j => hE _ _ _ _
  obtain ⟨h, hm⟩ := hsym.limit hs.tendsto_atTop hl
  refine ⟨s, hs, ⟨F, he.spin hμ h.even, ?_,
    fun A G => DFunLike.congr_fun (he.sigma h.symmetric A) G,
    fun G => DFunLike.congr_fun (he.trace h.trace) G⟩, hf⟩
  exact Rational.eval_mirror hμ F (fun z hz => he.mirror hμ (hm z hz))

end StressTensor.Kernel
end
