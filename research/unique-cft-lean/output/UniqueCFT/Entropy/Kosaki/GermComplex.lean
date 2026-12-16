module

public import UniqueCFT.Entropy.Kosaki.ComplexVector
public import UniqueCFT.Entropy.Kosaki.GermReflection

/-! The reflection pairing on the complex bulk Hilbert space.
Only the real projection limit and the real symmetry identities
need to be transported from the lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set MeasureTheory Submodule
open scoped ComplexConjugate ComplexInnerProductSpace

/-- Projection of a dense test family in a larger subspace is dense
in the smaller Hilbert space. -/
theorem germ_projection_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P A : Submodule ℂ E} [P.HasOrthogonalProjection] (ha : P ≤ A)
    {D : Set E} (hd : (A : Set E) ⊆ closure D) :
    Dense (P.orthogonalProjectionOnto '' D) := by
  intro u
  have he : P.orthogonalProjectionOnto u.val = u :=
    Subtype.ext (starProjection_eq_self_iff.mpr u.property)
  have hm : MapsTo P.orthogonalProjectionOnto D (P.orthogonalProjectionOnto '' D) :=
    mapsTo_image _ _
  exact he ▸ hm.closure P.orthogonalProjectionOnto.continuous (hd (ha u.property))

variable {Ω : Type*} {m a : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {R : Ω → Ω}

theorem complex_lpMeas_le (h : lpMeas ℝ ℝ m 2 μ ≤ lpMeas ℝ ℝ a 2 μ) :
    lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ a 2 μ := by
  intro v hv
  rw [← complexVector_parts v]
  exact Submodule.add_mem _ (complexVector_mem (h (realPart_mem hv)))
    (Submodule.smul_mem _ _ (complexVector_mem (h (imagPart_mem hv))))

theorem complex_reflection_fixed (hR : MeasurePreserving R μ μ)
    (hθ : ∀ x ∈ lpMeas ℝ ℝ m 2 μ, Lp.compMeasurePreservingₗᵢ ℝ R hR x = x)
    {u : Lp ℂ 2 μ} (hu : u ∈ lpMeas ℂ ℂ m 2 μ) :
    Lp.compMeasurePreservingₗᵢ ℂ R hR u = u := by
  rw [← complexVector_parts u, map_add, map_smul, complexVector_comp, complexVector_comp,
    hθ _ (realPart_mem hu), hθ _ (imagPart_mem hu)]

variable [(lpMeas ℝ ℝ m 2 μ).HasOrthogonalProjection]
    [(lpMeas ℂ ℂ m 2 μ).HasOrthogonalProjection] {B : Submodule ℝ (Lp ℝ 2 μ)}
    {x y : Lp ℂ 2 μ}

theorem GermSeparation.reflected_complex
    (h : GermSeparation (lpMeas ℝ ℝ m 2 μ) (lpMeas ℝ ℝ a 2 μ) B)
    (hR : MeasurePreserving R μ μ)
    (hθ : ∀ u ∈ lpMeas ℝ ℝ m 2 μ, Lp.compMeasurePreservingₗᵢ ℝ R hR u = u)
    (hs : ∀ u ∈ lpMeas ℝ ℝ a 2 μ, Lp.compMeasurePreservingₗᵢ ℝ R hR u ∈ B)
    (hx : x ∈ lpMeas ℂ ℂ a 2 μ) (hy : y ∈ lpMeas ℂ ℂ a 2 μ) :
    ⟪Lp.compMeasurePreservingₗᵢ ℂ R hR x, y⟫ =
      ⟪(lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto x,
        (lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto y⟫ := by
  let P := lpMeas ℂ ℂ m 2 μ
  change _ = ⟪P.starProjection x, P.starProjection y⟫
  have he (u : Lp ℝ 2 μ) (hu : u ∈ lpMeas ℝ ℝ a 2 μ)
      (v : Lp ℝ 2 μ) (hv : v ∈ lpMeas ℝ ℝ a 2 μ) :
      ⟪Lp.compMeasurePreservingₗᵢ ℂ R hR (complexVector u), complexVector v⟫ =
        ⟪P.starProjection (complexVector u), P.starProjection (complexVector v)⟫ := by
    unfold P
    rw [complexVector_comp, complexVector_project, complexVector_project,
      complexVector_inner, complexVector_inner, h.reflected hθ hs hu hv]
  rw [← complexVector_parts x, ← complexVector_parts y]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, he _ (realPart_mem hx) _ (realPart_mem hy),
    he _ (realPart_mem hx) _ (imagPart_mem hy), he _ (imagPart_mem hx) _ (realPart_mem hy),
    he _ (imagPart_mem hx) _ (imagPart_mem hy)]

theorem GermSeparation.reflected_integral
    (h : GermSeparation (lpMeas ℝ ℝ m 2 μ) (lpMeas ℝ ℝ a 2 μ) B)
    (hR : MeasurePreserving R μ μ)
    (hθ : ∀ u ∈ lpMeas ℝ ℝ m 2 μ, Lp.compMeasurePreservingₗᵢ ℝ R hR u = u)
    (hs : ∀ u ∈ lpMeas ℝ ℝ a 2 μ, Lp.compMeasurePreservingₗᵢ ℝ R hR u ∈ B)
    (hx : x ∈ lpMeas ℂ ℂ a 2 μ) (hy : y ∈ lpMeas ℂ ℂ a 2 μ)
    {U V : Ω → ℂ} (hu : x =ᵐ[μ] U) (hv : y =ᵐ[μ] V) :
    (∫ ω, conj (U (R ω)) * V ω ∂μ) =
      ⟪(lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto x,
        (lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto y⟫ := by
  rw [← h.reflected_complex hR hθ hs hx hy, L2.inner_def]
  apply integral_congr_ae
  have he : Lp.compMeasurePreservingₗᵢ ℂ R hR x =ᵐ[μ] U ∘ R :=
    (Lp.coeFn_compMeasurePreserving x hR).trans (hR.quasiMeasurePreserving.ae_eq_comp hu)
  filter_upwards [he, hv] with ω h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, Function.comp_apply, mul_comm]

end UniqueCFT.Entropy.Kosaki
end
