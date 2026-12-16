module

public import UniqueCFT.Observation.MaskReport
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Read local signals and noises from a single finite Gaussian report.
The adjoint of each isometric inclusion is the corresponding orthogonal
readout. It preserves the standard Gaussian law and commutes with the
same visible-region masks on both spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section Gaussian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (U : E →ₗᵢ[ℝ] F)

/-- The local coordinates of a larger report. -/
def readProjection : F →L[ℝ] E :=
  (LinearMap.adjoint U.toLinearMap).toContinuousLinearMap

theorem readProjection_inner_left (x : E) (y : F) :
    ⟪readProjection U y, x⟫ = ⟪y, U x⟫ :=
  LinearMap.adjoint_inner_left U.toLinearMap x y

theorem readProjection_inner_right (x : E) (y : F) :
    ⟪x, readProjection U y⟫ = ⟪U x, y⟫ :=
  LinearMap.adjoint_inner_right U.toLinearMap x y

@[simp] theorem readProjection_apply (x : E) : readProjection U (U x) = x := by
  apply ext_inner_left ℝ
  intro v
  rw [readProjection_inner_right, U.inner_map_map]

/-- A density depending only on the embedded signal sees precisely
the local readout of its input. -/
theorem Mixture.density_readProjection {I : Type*} [Fintype I] (p : I → ℝ)
    (A : I → E) (y : F) :
    Mixture.density p A (readProjection U y) = Mixture.density p (U ∘ A) y := by
  simp only [Mixture.density, Gaussian.kernel, readProjection_inner_right,
    Function.comp_apply, U.norm_map]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem measurePreserving_readProjection :
    MeasurePreserving (readProjection U) (stdGaussian F) (stdGaussian E) := by
  refine ⟨(readProjection U).continuous.measurable, Measure.ext_of_charFun ?_⟩
  funext t
  calc
    _ = charFun (stdGaussian F) (U t) := by
      rw [charFun_apply, charFun_apply, integral_map (readProjection U).continuous.aemeasurable]
      · simp only [readProjection_inner_left]
      · fun_prop
    _ = _ := by rw [charFun_stdGaussian, charFun_stdGaussian, U.norm_map]

theorem measurePreserving_readProjection_pair :
    MeasurePreserving (Prod.map (readProjection U) (readProjection U))
      ((stdGaussian F).prod (stdGaussian F)) ((stdGaussian E).prod (stdGaussian E)) :=
  (measurePreserving_readProjection U).prod (measurePreserving_readProjection U)

end Gaussian

namespace StableMask

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {S : Set X} {T : Set Y}
    {V : Submodule ℝ (Lp ℝ 2 μ)} {W : Submodule ℝ (Lp ℝ 2 ν)}
    (h : StableMask V S) (k : StableMask W T)

/-- Move a switch from the observation to the two parts of the test. -/
theorem inner_parts (x y z : V) :
    ⟪x, h.select y z⟫ = ⟪h.select x 0, y⟫ + ⟪h.select 0 x, z⟫ := by
  have he := LinearIsometryEquiv.inner_map_map (𝕜 := ℝ) (E := WithLp 2 (V × V))
    (E' := WithLp 2 (V × V)) h.switchIsometry (WithLp.toLp 2 (x, 0))
    (h.switchIsometry (WithLp.toLp 2 (y, z)))
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at he
  change ⟪h.select x 0, h.select (h.select y z) (h.select z y)⟫ +
    ⟪h.select 0 x, h.select (h.select z y) (h.select y z)⟫ =
      ⟪x, h.select y z⟫ + ⟪(0 : V), h.select z y⟫ at he
  rw [h.select_twice, h.select_twice, inner_zero_left, add_zero] at he
  exact he.symm

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- If the two spaces cut the same pieces, the local readout of a switch
agrees exactly with switching the two local readouts. -/
theorem readProjection_select (U : V →ₗᵢ[ℝ] W)
    (hU : ∀ x y, U (h.select x y) = k.select (U x) (U y)) (y z : W) :
    readProjection U (k.select y z) = h.select (readProjection U y) (readProjection U z) := by
  apply ext_inner_left ℝ
  intro x
  rw [readProjection_inner_right, k.inner_parts, h.inner_parts, readProjection_inner_right,
    readProjection_inner_right, hU, hU, map_zero]

end StableMask

end UniqueCFT.Observation
end
