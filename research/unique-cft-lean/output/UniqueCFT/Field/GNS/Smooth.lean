module

public import UniqueCFT.Field.GNS.Derivative
import UniqueCFT.Field.GNS.Differential

/-! The single-field vacuum orbit is C¹ in all spacetime directions.
Its tangent is the field evaluated on a translated derivative of the
test, and the original vector belongs to every line-generator domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom Filter
open scoped Topology

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)

/-- One-field tangent at the origin, linear in the translation direction. -/
def tangent (f : Letter d) : Point d →ₗ[ℝ] space R where
  toFun v := one R (testDerivative v f)
  map_add' v w := by
    have he : testDerivative (v+w) f = testDerivative v f + testDerivative w f := by
      ext x
      simp [testDerivative_apply, map_add, add_comm]
    rw [he]
    exact (insertion R []).map_add _ _
  map_smul' c v := by
    have he : testDerivative (c • v) f = c • testDerivative v f := by
      ext x
      simp [testDerivative_apply, map_smul]
    rw [he]
    exact (insertion R []).map_smul _ _

/-- The differential at an arbitrary base point. -/
def tangentAt (f : Letter d) (x : Point d) : Point d →L[ℝ] space R :=
  ((translation R x).restrictScalars ℝ).comp (tangent R f).toContinuousLinearMap

theorem continuous_tangentAt (f : Letter d) : Continuous (tangentAt R f) :=
  continuous_clm_apply.mpr fun v => continuous_translation R (tangent R f v)

theorem hasFDerivAt_one (f : Letter d) (x : Point d) :
    HasFDerivAt (fun y => translation R y (one R f)) (tangentAt R f x) x :=
  hasFDerivAt_of_lines (continuous_tangentAt R f) (hasDerivAt_one R f) x

theorem fderiv_one (f : Letter d) (x v : Point d) :
    fderiv ℝ (fun y => translation R y (one R f)) x v = translation R x (tangent R f v) :=
  DFunLike.congr_fun (hasFDerivAt_one R f x).fderiv v

theorem contDiff_one (f : Letter d) :
    ContDiff ℝ 1 (fun x => translation R x (one R f)) := by
  rw [contDiff_one_iff_fderiv]
  exact ⟨fun x => (hasFDerivAt_one R f x).differentiableAt,
    (continuous_tangentAt R f).congr fun x => (hasFDerivAt_one R f x).fderiv.symm⟩

/-- Generator membership for the group in any direction. -/
theorem one_mem_generatorDomain (f : Letter d) (v : Point d) :
    one R f ∈ (timeGroup R v).generatorDomain := by
  refine ⟨Complex.I⁻¹ • tangent R f v, ?_⟩
  simpa only [zero_add, zero_smul, translation_zero, one_apply_eq_self, timeGroup_apply] using!
    (hasDerivAt_one_zero R f v).tendsto_slope_zero.const_smul Complex.I⁻¹

end UniqueCFT.GNS
end
