module

public import UniqueCFT.Observation.MaskReadout
public import UniqueCFT.Observation.GaussianSplit

/-!
A measurable spatial cut of an arbitrary finite-dimensional report.
The two restricted image spaces stay finite-dimensional even if the
original representation is not invariant under multiplication by the mask.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.SpatialCut

open MeasureTheory Filter
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (L : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (hA : MeasurableSet A)

/-- Interior part of an observation profile. -/
def inside : E →ₗ[ℝ] Lp ℝ 2 μ := (maskProjection μ hA).comp L.toLinearMap

/-- Exterior part of an observation profile. -/
def outside : E →ₗ[ℝ] Lp ℝ 2 μ := L.toLinearMap - inside L hA

/-- The possibly larger product space obtained by adjoining the two pieces
of every report direction. -/
abbrev Space := WithLp 2 (↥(outside L hA).range × ↥(inside L hA).range)

theorem pieces_norm (x : E) :
    ‖outside L hA x‖ ^ 2 + ‖inside L hA x‖ ^ 2 = ‖x‖ ^ 2 := by
  change ‖L x - maskProjection μ hA (L x)‖ ^ 2 + ‖maskProjection μ hA (L x)‖ ^ 2 = _
  have he := switchInput_norm_sq hA 0 (L x)
  simpa only [switchInput_projection hA, map_zero, zero_add, sub_zero, add_zero, norm_zero,
    zero_pow (by decide : 2 ≠ 0), L.norm_map] using he

/-- Embed the original space in the product of the two finite ranges. -/
def inclusion : E →ₗᵢ[ℝ] Space L hA where
  toLinearMap := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((outside L hA).rangeRestrict.prod (inside L hA).rangeRestrict)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact pieces_norm L hA x

theorem inclusion_fst (x : E) :
    (inclusion L hA x).fst.val = outside L hA x := rfl

theorem inclusion_snd (x : E) :
    (inclusion L hA x).snd.val = inside L hA x := rfl

theorem inside_ae (x : E) : ⇑(inside L hA x) =ᵐ[μ] A.indicator (L x) :=
  maskProjection_apply hA (L x)

theorem inside_zero (x : E) (hz : ∀ᵐ y ∂μ, y ∈ A → L x y = 0) :
    (inclusion L hA x).snd = 0 := by
  apply Subtype.ext
  rw [inclusion_snd]
  apply Lp.ext
  filter_upwards [inside_ae L hA x, hz, Lp.coeFn_zero ℝ 2 μ] with y hy h he
  change inside L hA x y = (0 : Lp ℝ 2 μ) y
  rw [hy, he]
  by_cases ha : y ∈ A
  · exact (Set.indicator_of_mem ha _).trans (h ha)
  · exact Set.indicator_of_notMem ha _

theorem outside_zero (x : E) (hz : ∀ᵐ y ∂μ, y ∉ A → L x y = 0) :
    (inclusion L hA x).fst = 0 := by
  have he : L x = inside L hA x := by
    apply Lp.ext
    filter_upwards [inside_ae L hA x, hz] with y hy h
    rw [hy]
    by_cases ha : y ∈ A
    · exact (Set.indicator_of_mem ha _).symm
    · exact (h ha).trans (Set.indicator_of_notMem ha _).symm
  apply Subtype.ext
  change L x - inside L hA x = 0
  exact sub_eq_zero.mpr he

/-- Disjoint input cell supports stay orthogonal after restriction, even
when a single input cell crosses the cut. -/
theorem inside_orthogonal (x y : E) (h : ∀ᵐ z ∂μ, L x z = 0 ∨ L y z = 0) :
    ⟪(inclusion L hA x).snd, (inclusion L hA y).snd⟫ = 0 := by
  rw [Submodule.coe_inner, inclusion_snd, inclusion_snd, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [inside_ae L hA x, inside_ae L hA y, h] with z hx hy hz
  rw [Real.inner_apply, hx, hy]
  by_cases ha : z ∈ A
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
    exact mul_eq_zero.mpr hz
  · rw [Set.indicator_of_notMem ha, zero_mul]
    rfl

end UniqueCFT.Observation.SpatialCut
end
