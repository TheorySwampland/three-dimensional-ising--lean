module

public import UniqueCFT.Field.GNS.Test
public import UniqueCFT.Field.GNS.Time
import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz

/-! Translation derivatives of real fields applied to the vacuum.
The Schwartz difference quotient is taken before completion, so no
pointwise field derivative is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom Filter
open scoped Topology

variable {d : ℕ}

/-- The transpose of differentiation of a point insertion along v. -/
def testDerivative (v : Point d) (f : Letter d) : Letter d :=
  -LineDeriv.lineDerivOp v f

@[simp] theorem testDerivative_apply (v : Point d) (f : Letter d) (x : Point d) :
    testDerivative v f x = -fderiv ℝ f x v := by
  rw [testDerivative, neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- Strong Schwartz convergence of the difference quotients of
real translated tests. -/
theorem tendsto_shift_quotient (v : Point d) (f : Letter d) :
    Tendsto (fun t : ℝ => t⁻¹ • (shift (t • v) f - f)) (𝓝[≠] 0) (𝓝 (testDerivative v f)) := by
  let g : SchwartzMap (Point d) ℂ := SchwartzMap.postcompCLM Complex.ofRealCLM f
  let r : SchwartzMap (Point d) ℂ →L[ℝ] Letter d := SchwartzMap.postcompCLM Complex.reCLM
  have he (t : ℝ) : r (SCV.translateSchwartz (t • (-v)) g) = shift (t • v) f := by
    ext x
    change (SCV.translateSchwartz (t • (-v)) g x).re = f (x - t • v)
    rw [SCV.translateSchwartz_apply, smul_neg, ← sub_eq_add_neg]
    rfl
  have hr : r g = f := by ext; rfl
  have hd : r (LineDeriv.lineDerivOp (-v) g) = testDerivative v f := by
    ext x
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt).fderiv
    change (LineDeriv.lineDerivOp (-v) g x).re = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, testDerivative_apply]
    have hg : fderiv ℝ g x = Complex.ofRealCLM.comp (fderiv ℝ f x) := h
    rw [hg, ContinuousLinearMap.comp_apply, map_neg]
    rfl
  have ht := (r.continuous.tendsto _).comp
    (OSReconstruction.tendsto_diffQuotient_translateSchwartz_zero g (-v))
  simpa only [Function.comp_def, map_smul, map_sub, he, hr, hd] using ht

variable [NeZero d] (R : WightmanFamily d)

/-- The GNS vector of a single test. -/
def one (f : Letter d) : space R := vector R [f]

/-- At the origin a translated field differentiates into the field of
the transposed test derivative. -/
theorem hasDerivAt_one_zero (f : Letter d) (v : Point d) :
    HasDerivAt (fun t : ℝ => translation R (t • v) (one R f))
      (one R (testDerivative v f)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := ((insertion R []).continuous.tendsto _).comp (tendsto_shift_quotient v f)
  simpa only [one, Function.comp_def, map_smul, map_sub, insertion_apply, zero_add, zero_smul,
    translation_zero, one_apply_eq_self, translation_vector, List.map_cons, List.map_nil] using ht

/-- The same formula at any base point of any affine line. -/
theorem hasDerivAt_one (f : Letter d) (x v : Point d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => translation R (x + s • v) (one R f))
      (translation R (x + t • v) (one R (testDerivative v f))) t := by
  let a := x + t • v
  have hd := ((translation R a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_one_zero R f v)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hd.tendsto_slope_zero.congr fun s => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, translation_zero,
    one_apply_eq_self, add_smul, ← add_assoc, a]
  rw [translation_add R (x + t • v) (s • v)]
  rfl

end UniqueCFT.GNS
end
