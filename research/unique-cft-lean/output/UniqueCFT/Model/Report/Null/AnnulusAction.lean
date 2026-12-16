module

public import UniqueCFT.Analysis.Rigidity.Ward.AnnulusSupport
public import UniqueCFT.Conformal.Radial.Mirror
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The cutoff difference on a logarithmic shell intertwines
reflections with their linear action on values. The integrand is
allowed to be singular at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTInfra.Foundation Rigidity Rigidity.Ward _root_.UniqueCFT.Radial

theorem mirror_volume (y : Point 2) : MeasurePreserving (mirror y).motion volume volume := by
  have hdet : |(householder y).det| = 1 := by
    have hh := congrArg Matrix.det (householder_orthogonal y)
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hh
    exact (abs_eq_iff_mul_self_eq.mpr (hh.trans (one_mul _).symm)).trans (abs_one)
  have hn : (householder y).det ≠ 0 := abs_pos.mp (hdet.symm ▸ one_pos)
  refine ⟨(mirror y).motion.continuous.measurable,?_⟩
  rw [show ⇑(mirror y).motion = (householder y).mulVec from funext (mirror_motion y),
    ← Matrix.coe_mulVecLin,← Matrix.toLin'_apply',Real.map_matrix_volume_pi_eq_smul_volume_pi hn,
    abs_inv,hdet,inv_one,ENNReal.ofReal_one,one_smul]

theorem annulus_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : ℝ} {χ : Profile.Vector → ℝ} {f : Profile.Vector → E}
    (hχ : Profile.Cutoff χ R) (hf : ContinuousOn f {z | z ≠ 0})
    (y : Point 2) (T : Module.End ℝ E)
    (he : ∀ z, χ ((mirror y).motion z) = χ z)
    (ht : ∀ z, z ≠ 0 → T (f z) = f ((mirror y).motion z)) (t : ℝ) :
    T (annulus χ f t) = annulus χ f t := by
  have := FiniteDimensional.completeSpace ℝ E
  let g (z : Profile.Vector) := (χ (Real.exp (-t) • z) - χ z) • f z
  let S : E →L[ℝ] E := ⟨T,LinearMap.continuous_of_finiteDimensional T⟩
  have hi : Integrable g := annulus_integrable hχ hf t
  change S (∫ z, g z) = ∫ z, g z
  rw [← S.integral_comp_comm hi]
  refine Eq.trans ?_ ((mirror_volume y).integral_comp (mirror y).motion.measurableEmbedding g)
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z = 0
  · subst z
    simp [g]
  change S (g z) = g ((mirror y).motion z)
  unfold g
  rw [map_smul,he,← mirror_smul,he]
  exact congrArg ((χ (Real.exp (-t) • z) - χ z) • ·) (ht z hz)

end UniqueCFT.Report.Null
end
