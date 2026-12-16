module

public import UniqueCFT.Observation.MaskReadout
public import UniqueCFT.Observation.MaskSpaceMirror

/-! Act on the original pair of Gaussian samples by a symmetry specified
only on one local report. The lifted action fixes the orthogonal
complement and intertwines the local Gaussian projections exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (U : E →ₗᵢ[ℝ] F) (R : E ≃ₗᵢ[ℝ] E)

/-- The component orthogonal to the embedded local report is unchanged. -/
def liftReadout (y : F) : F :=
  y - U (readProjection U y) + U (R (readProjection U y))

theorem readProjection_liftReadout (y : F) :
    readProjection U (liftReadout U R y) = R (readProjection U y) := by
  rw [liftReadout, map_add, map_sub, readProjection_apply, sub_self, zero_add, readProjection_apply]

theorem liftReadout_inv (y : F) : liftReadout U R.symm (liftReadout U R y) = y := by
  rw [liftReadout, readProjection_liftReadout, R.symm_apply_apply, liftReadout]
  abel

theorem norm_liftReadout (y : F) : ‖liftReadout U R y‖ = ‖y‖ := by
  have he (x : E) : ⟪y - U (readProjection U y), U x⟫ = 0 := by
    rw [inner_sub_left, U.inner_map_map, readProjection_inner_left, sub_self]
  have hn (x : E) : ‖y - U (readProjection U y) + U x‖ ^ 2 =
      ‖y - U (readProjection U y)‖ ^ 2 + ‖x‖ ^ 2 := by
    rw [norm_add_sq_real, he, U.norm_map, mul_zero, add_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [liftReadout, hn, R.norm_map, ← hn, sub_add_cancel]

/-- Extend a local isometry to the entire joint observation space. -/
def liftReadoutIsometry : F ≃ₗᵢ[ℝ] F where
  toFun := liftReadout U R
  invFun := liftReadout U R.symm
  left_inv := liftReadout_inv U R
  right_inv := liftReadout_inv U R.symm
  map_add' x y := by simp only [liftReadout, map_add]; abel
  map_smul' c y := by simp only [liftReadout, map_smul, RingHom.id_apply, smul_add, smul_sub]
  norm_map' := norm_liftReadout U R

theorem liftReadout_of_orthogonal (y : F) (hy : ∀ x : E, ⟪y, U x⟫ = 0) :
    liftReadout U R y = y := by
  have hz : readProjection U y = 0 := by
    apply ext_inner_right ℝ
    intro x
    rw [readProjection_inner_left, hy, inner_zero_left]
  simp only [liftReadout, hz, map_zero, sub_zero, add_zero]

variable [MeasurableSpace F] [BorelSpace F]

theorem measurePreserving_liftReadout :
    MeasurePreserving (liftReadout U R) (stdGaussian F) (stdGaussian F) :=
  ⟨(liftReadoutIsometry U R).continuous.measurable, stdGaussian_map (liftReadoutIsometry U R)⟩

def liftNoisePair : (F × F) ≃ᵐ (F × F) :=
  let e := (liftReadoutIsometry U R).toHomeomorph.toMeasurableEquiv
  MeasurableEquiv.prodCongr e e

theorem measurePreserving_liftNoisePair :
    MeasurePreserving (liftNoisePair U R) ((stdGaussian F).prod (stdGaussian F))
      ((stdGaussian F).prod (stdGaussian F)) :=
  (measurePreserving_liftReadout U R).prod (measurePreserving_liftReadout U R)

theorem readProjection_liftNoisePair (z : F × F) :
    Prod.map (readProjection U) (readProjection U) (liftNoisePair U R z) =
      (R (readProjection U z.1), R (readProjection U z.2)) :=
  Prod.ext (readProjection_liftReadout U R _) (readProjection_liftReadout U R _)

end UniqueCFT.Observation
end
