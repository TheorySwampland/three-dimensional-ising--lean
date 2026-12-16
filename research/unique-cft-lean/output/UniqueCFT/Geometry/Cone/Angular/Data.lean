module

public import UniqueCFT.Geometry.Cone.Cut

/-! Scalar inputs for the angular comparison at a fixed endpoint.
The family of admissible inverse radii only has to be closed under
pointwise maxima and minima. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Filter Set
open scoped Topology

/-- An order reversing valuation on a family of profiles. -/
structure ProfileValue (S : Set (ℝ → ℝ)) (H : (ℝ → ℝ) → ℝ) : Prop where
  mono : AntitoneOn H S
  sup : ∀ F G, F ∈ S → G ∈ S → F ⊔ G ∈ S
  inf : ∀ F G, F ∈ S → G ∈ S → F ⊓ G ∈ S
  split : ∀ F G, F ∈ S → G ∈ S → H F + H G = H (F ⊔ G) + H (F ⊓ G)

/-- At one cutoff, the tilted and vertical diamonds have readings in
the same valuation. The extension may depend on both t and ε. -/
def ProfilePair (ε t : ℝ) (F L : ℝ → ℝ) : Prop :=
  ∃ (S : Set (ℝ → ℝ)) (H : (ℝ → ℝ) → ℝ), ProfileValue S H ∧
    (∀ θ, tilted ε t θ ∈ S ∧ H (tilted ε t θ) = F θ) ∧
    ∀ a ∈ Icc t (t / ε), vertical a ∈ S ∧ H (vertical a) = L a

/-- The limit on the cone side of the angular average. -/
def CapSide (_t b : ℝ) (H : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ → ℝ, Integrable C turn ∧
    (∀ᵐ θ ∂turn, Tendsto (fun ε => H ε θ) (𝓝[>] 0) (𝓝 (C θ))) ∧ mean C = b

end UniqueCFT.Geometry.Cone
end
