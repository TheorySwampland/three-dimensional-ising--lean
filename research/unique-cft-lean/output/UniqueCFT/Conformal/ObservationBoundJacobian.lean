module

public import UniqueCFT.Observation.MaskFrame
public import UniqueCFT.Conformal.Flow
public import Mathlib.MeasureTheory.Function.Jacobian

/-! The spatial derivative of a special conformal map is its local
orthogonal frame times a scalar. The frame is the same one used when
replacing a global deformation by the local observation model. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Differential in the spatial argument at a regular point. -/
def specialDifferential (b z : Point 2) : Point 2 →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap
    ((specialDenom b z)⁻¹ • (localFrame b z).toLin')

variable {b z : Point 2}

private theorem specialMap_line (hz : 0 < specialDenom b z) (v : Point 2) :
    HasDerivAt (fun t : ℝ => specialMap b (z + t • v)) (specialDifferential b z v) 0 := by
  let A := LinearMap.toContinuousLinearMap (localFrame b z).toLin'
  have h₀ : 0 < specialDenom ((0 : ℝ) • specialMap z b) v := by
    simp [specialDenom, sqLength]
  have hp := (hasDerivAt_specialDenom h₀).continuousAt.eventually (lt_mem_nhds h₀)
  have hv := A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_specialMap h₀)
  have hh := (((hasDerivAt_id' (0 : ℝ)).div_const (specialDenom b z)).smul hv).const_add
    (specialMap b z)
  have he := hh.congr_of_eventuallyEq
    (f₁ := fun t : ℝ => specialMap b (z + t • v))
    (hp.mono fun t ht => specialMap_recenter hz (r := t) (x := v) ht)
  apply he.congr_deriv
  simp only [zero_div, zero_smul, zero_add, one_div, Function.comp_apply]
  have hx : specialMap 0 v = v := by simp [specialMap, specialDenom, sqLength]
  rw [hx]
  rfl

theorem hasFDerivAt_specialMap (hz : 0 < specialDenom b z) :
    HasFDerivAt (specialMap b) (specialDifferential b z) z := by
  have hd : DifferentiableAt ℝ (specialDenom b) z := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  have hs : DifferentiableAt ℝ (specialMap b) z := by
    unfold specialMap
    exact (hd.inv hz.ne').smul (by unfold sqLength dotProduct; fun_prop)
  have he : fderiv ℝ (specialMap b) z = specialDifferential b z := by
    apply ContinuousLinearMap.ext
    intro v
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
    have hd' : HasFDerivAt (specialMap b) (fderiv ℝ (specialMap b) z) (z + (0 : ℝ) • v) := by
      simpa using hs.hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (l := specialMap b) (l' := fderiv ℝ (specialMap b) z)
      (f := fun t : ℝ => z + t • v) 0 hd' hline).unique (specialMap_line hz v)
  exact he ▸ hs.hasFDerivAt

theorem abs_det_localFrame (hz : 0 < specialDenom b z) : |(localFrame b z).det| = 1 := by
  have h := congrArg Matrix.det (localFrame_orthogonal hz)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  rcases sq_eq_one_iff.mp h with he | he <;> simp [he]

/-- The Jacobian uses physical dimension three, independently of the
dimension of the finite-dimensional Gaussian report space. -/
theorem abs_det_specialDifferential (hz : 0 < specialDenom b z) :
    |(specialDifferential b z).det| = (specialDenom b z)⁻¹ ^ 3 := by
  change |LinearMap.det ((specialDenom b z)⁻¹ • (localFrame b z).toLin')| = _
  rw [LinearMap.det_smul, LinearMap.det_toLin', abs_mul, abs_det_localFrame hz, mul_one,
    abs_of_pos (pow_pos (inv_pos.mpr hz) _)]
  simp

end UniqueCFT.Observation
end
