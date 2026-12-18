module

public import StressTensor.Color.Vanishing
public import StressTensor.ParityBridge.Existence

/-! For nonzero lowest states the combined detectors survive on every
sufficiently long annulus. Thus separated pair cancellation on arbitrarily
long annuli contradicts the representation, even for varying kernels. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone StressTensor.Separation StressTensor.ParityBridge
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y : Space μ} {A : Set (Space μ)}

/-- Neither the test family nor the representing kernel need be
uniform in the radius. -/
theorem zero_or_zero (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (h : ∃ᶠ t : ℝ in atTop, ∃ (E : MatrixElement) (R : ℝ),
      Represents hcf.1 t x y E R ∧ Separation.Symmetric E ∧ separated E) :
    x = 0 ∨ y = 0 := by
  by_cases nx : x = 0
  · exact .inl nx
  right
  by_contra ny
  obtain ⟨t, ⟨E, R, hr, he, hs⟩, n, c, f, hc, hf, hΩ, hd, hn⟩ :=
    (h.and_eventually (eventual_nonzero_sandwich hx hy nx ny)).exists
  exact hn (sandwich_zero hy hr he hs hc hf hΩ hd)

/-- Strict dual pairing on the cone at energy three. -/
theorem strict (h : ∀ x ∈ sectionAtThree hμ hcf A, ∀ y, Lowest hμ hcf y →
    Dual (sectionAtThree hμ hcf A) y → ⟪x,y⟫ = 0 →
    ∃ᶠ t : ℝ in atTop, ∃ (E : MatrixElement) (R : ℝ),
      Represents hcf.1 t x y E R ∧ Separation.Symmetric E ∧ separated E) :
    Strict (Lowest hμ hcf) (sectionAtThree hμ hcf A) :=
  fun _ hx _ hy hd ho => zero_or_zero hx.2 hy (h _ hx _ hy hd ho)

end StressTensor.Color
end
