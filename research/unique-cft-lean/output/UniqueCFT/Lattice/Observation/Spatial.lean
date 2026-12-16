module

public import UniqueCFT.Lattice.Observation.ArrayInclusion
public import UniqueCFT.Lattice.Observation.Cut
public import UniqueCFT.Observation.Erasure.Spatial

/-!
Local reports from spatially disjoint signal profiles. The cut can be
measurable and the model and input cells need not be aligned. A pair of
finite ranges is constructed afresh for the chosen cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory ProbabilityTheory Filter Gaussian Overlap Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D I : Finset Site} {v : ↥D → E} {a : ↥I → E} {S P : Finset ↥D} {U : Finset ↥I}
    {ν : CriticalState} {s t ℓ d p : ℝ} {m : ↥D} {n : ℕ}
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ}

/-- Distinct cells of one array have disjoint support up to null sets. -/
def SpatialCells (L : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : ↥D → E) : Prop :=
  ∀ i j, i ≠ j → ∀ᵐ z ∂μ, L (v i) z = 0 ∨ L (v j) z = 0

theorem SpatialCells.orthogonal (h : SpatialCells L v) : Signal.Orthogonal v := by
  intro i j hij
  rw [← L.inner_map_map, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h i j hij] with z hz
  rw [Real.inner_apply]
  exact mul_eq_zero.mpr hz

private theorem orthogonal_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (hv : Signal.Orthogonal v) : Signal.Orthogonal (e ∘ v) := by
  intro i j hij
  rw [Function.comp_apply, Function.comp_apply, e.inner_map_map]
  exact hv hij

private theorem range_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (h : InteractionRange v a s t) : InteractionRange (e ∘ v) (e ∘ a) s t := by
  intro i j hij k l hk hl
  simp only [Function.comp_apply, e.inner_map_map] at hk hl
  exact h i j hij k l hk hl

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem LocalReport.of_spatial (hA : MeasurableSet A)
    (hp : 1 ≤ 2 * p) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hv : Signal.Orthogonal v) (ha : SpatialCells L a)
    (hin : ∀ i ∈ S, ∀ᵐ z ∂μ, z ∉ A → L (v i) z = 0)
    (hout : ∀ i ∉ S, ∀ᵐ z ∂μ, z ∈ A → L (v i) z = 0)
    (hinput : ∀ k ∉ U, ∀ᵐ z ∂μ, z ∈ A → L (a k) z = 0)
    (hvis : InteractionRange v a s (ℓ * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ ℓ * s)
    (hdiam' : ∀ i j : ↥U, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ ℓ * t)
    (hm : ∀ i, 2 * p * ‖v i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t)
    (hsep : ∀ i ∈ S, ∀ j ∈ P, ⌊s⌋₊ < latticeRadius (j.val - i.val))
    (hz : ∀ i : ↥D, latticeRadius (i.val - m.val) ≤ n → i ∈ S) :
    LocalReport ν D (arrayFieldLaw v a) P m n ℓ d p := by
  let B := (SpatialCut.outside L hA).range
  let F := (SpatialCut.inside L hA).range
  let : MeasurableSpace B := borel _
  let : BorelSpace B := ⟨rfl⟩
  let : MeasurableSpace F := borel _
  let : BorelSpace F := ⟨rfl⟩
  let e := SpatialCut.inclusion L hA
  let Q : SpatialCut.Space L hA ≃ₗᵢ[ℝ] WithLp 2 (B × F) := LinearIsometryEquiv.refl ℝ _
  have hc : WholeCut Q (e ∘ v) S :=
    ⟨fun i h => SpatialCut.outside_zero L hA _ (hin i h),
      fun i h => SpatialCut.inside_zero L hA _ (hout i h)⟩
  rw [← arrayFieldLaw_inclusion e v a]
  refine LocalReport.of_cut hc hp hs ht (orthogonal_map e hv) (orthogonal_map e ha.orthogonal) ?_ ?_
    (range_map e hvis) hdiam hdiam' ?_ ?_
    hsep hz
  · exact fun i j hij => SpatialCut.inside_orthogonal L hA _ _ (ha i j hij)
  · exact fun k hk => SpatialCut.inside_zero L hA _ (hinput k hk)
  · simpa only [Function.comp_apply, e.norm_map] using hm
  · simpa only [Function.comp_apply, e.norm_map] using hi

end UniqueCFT.Observation.Gibbs
end
