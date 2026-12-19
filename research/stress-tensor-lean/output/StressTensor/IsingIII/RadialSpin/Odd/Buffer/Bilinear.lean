module

public import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Product
public import StressTensor.IsingIII.RadialSpin.Odd.Density.Main

/-! Two applications of local magnetic detection. The inner radius
may depend on the exterior configuration and its chosen radius. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Density

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Shear.Element (point)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {u : Space μ} {U V : Set (Point 2)}

/-- To detect a bilinear form, locality in one slot is needed only
when the other entry belongs to its designated local space. -/
theorem of_bilinear (hu : Mode hcf.1 Δ u) (hb : Color.Reads (point hμ hcf.1 u))
    (hU : IsOpen U) (hV : IsOpen V) (B : Ambient μ →L[ℝ] Ambient μ →L[ℝ] ℝ)
    (hleft : ∀ G ∈ localSpace μ V, ∀ X : Ambient μ,
      (∀ Y ∈ localSpace μ Uᶜ, ⟪Y, X⟫ = 0) → B X G = 0)
    (hright : ∀ F ∈ localSpace μ U, ∀ X : Ambient μ,
      (∀ Y ∈ localSpace μ Vᶜ, ⟪Y, X⟫ = 0) → B F X = 0)
    (hz : ∀ (m : ℕ) (z : Config 2 m), Function.Injective z → (∀ i, z i ∈ V) →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (n : ℕ) (y : Config 2 n), Function.Injective y → (∀ i, y i ∈ U) →
        ∀ᶠ s : ℝ in 𝓝[>] 0,
          B (magneticProduct hμ hcf.1 u hu y s) (magneticProduct hμ hcf.1 u hu z r) = 0) :
    ∀ F ∈ localSpace μ U, ∀ G ∈ localSpace μ V, B F G = 0 := by
  intro F hF
  apply of_functional hμ hcf hu hb hV (B F) (hright F hF)
  intro m z hi hv
  filter_upwards [eventually_magneticProduct_local hμ hcf.1 hu hV hv, hz m z hi hv]
    with r hr ht
  exact of_functional hμ hcf hu hb hU (B.flip _) (hleft _ hr) ht F hF

end StressTensor.IsingIII.RadialSpin.Odd.Density
