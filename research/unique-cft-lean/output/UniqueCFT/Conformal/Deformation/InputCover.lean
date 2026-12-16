module

public import UniqueCFT.Conformal.Deformation.InputStep
public import UniqueCFT.Conformal.Deformation.PathExterior

/-!
The true input generally has its own physical image. At every fixed
mesh both the even sampling cells in that image and the model cells
can be covered by the same free box.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling

open Metric Overlap

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : Spin.AlignedGrid ν p μ Δ f s}
    {R w B r : ℝ} {z a x₀ : Point 2} {dose : Point 2 → ℝ}
    {ρ : Measure (Point 2)} {I : ℕ → Type}


theorem PatchStep.input_cover (h : PatchStep R w B z a a x₀ 0 0)
    (G : Spin.AlignedGrid ν p μ Δ f s) (hr : w ≤ r) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ patchImage w r x₀ 0 (patchMap z a a 0),
      evenSite (r * G.m n) x ∈ box m :=
  eventually_cover_even (mul_pos (h.scale.width.trans_le hr) (Nat.cast_pos.mpr (G.positive n)))
    (h.image_bounded hr)

namespace SpatialPath

variable (X : SpatialPath ρ G.sites) (F : ∀ n, SpatialFamily ρ (I n))
    (A : ∀ n, ↥(G.sites n) → (F n).span)

/-- The exterior true array represents the original input profile in the
restricted L² space, regardless of the intermediate stage. -/
theorem input_exterior (D : Set (Point 2))
    (ha : ∀ n i, ⇑(A n i).val =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z a a 0 i.val)
    (n : ℕ) (i : ↥(G.sites n)) :
    ⇑((X.piece F D n).subtypeₗᵢ (X.input F D A n i)) =ᵐ[ρ.restrict D]
      Spin.patchProfile ν p Δ (G.sampler n) dose z a a 0 i.val :=
  (X.input_ae F D A n i).trans (ae_restrict_of_ae (ha n i))

end SpatialPath


end UniqueCFT.Observation.Deformation
end
