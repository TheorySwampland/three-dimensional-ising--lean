module

public import AtlasTangent.Gaussian
public import ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit.Definition
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionGibbs
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! Variance normalization on every positive lattice, including coarse meshes. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.Model.Ising3D.ScalingLimit MeasureTheory
open ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit
  (cellMagnetization rootSecondMoment)

/-- The two-point sum is absolutely convergent even for noncompact smearings.
For a nonnegative test each single-site diagonal term is a lower bound. -/
theorem singleSite_le_secondMoment (ν : CriticalState) {a : ℝ} (ha : 0 < a)
    (f : RealTest) (hf : ∀ x, 0 ≤ f x) (x : Site) :
    (a ^ 3 * f (latticePoint a x)) ^ 2 ≤
      ∫ σ, (rawMagnetization a σ f) ^ 2 ∂ν.val.toMeasure := by
  let w (z : Site) := a ^ 3 * f (latticePoint a z)
  let F (z : Site × Site) (σ : SpinConfiguration) :=
    spinAtom a σ z.1 f * spinAtom a σ z.2 f
  have hw (z : Site) : 0 ≤ w z := mul_nonneg (pow_nonneg ha.le _) (hf _)
  have hs (σ : SpinConfiguration) :
      (∑' z, F z σ) = (rawMagnetization a σ f) ^ 2 := by
    have h := hasSum_apply ((isMagnetizationAtMesh ha).1 σ) f
    rw [sq]
    exact (h.mul h (summable_mul_of_summable_norm h.summable.norm h.summable.norm)).tsum_eq
  have hint (z : Site × Site) : Integrable (F z) ν.val.toMeasure := by
    have hc (y : Site) : Continuous (fun σ => spinAtom a σ y f) :=
      (continuous_eval_const f).comp (continuous_spinAtom a y)
    exact ((hc z.1).mul (hc z.2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha' (σ : SpinConfiguration) (y : Site) :
      spinAtom a σ y f = w y * spinValue σ y := mul_right_comm _ _ _
  have hsum : Summable fun z => ∫ σ, ‖F z σ‖ ∂ν.val.toMeasure := by
    have hnorm (σ : SpinConfiguration) (y : Site) : ‖spinAtom a σ y f‖ = ‖w y‖ := by
      rw [ha']
      cases h : σ y <;> simp [spinValue, h]
    have hw' : Summable fun y => ‖w y‖ := by
      simpa only [w, norm_mul] using (summable_norm_latticePoint ha f).mul_left ‖a ^ 3‖
    simp only [F, norm_mul, hnorm, integral_const, probReal_univ, one_smul]
    exact hw'.mul_of_nonneg hw' (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hpair (z : Site × Site) : (∫ σ, F z σ ∂ν.val.toMeasure) =
      w z.1 * w z.2 * spinCorrelation ν (z.2 - z.1) := by
    simp only [F, ha', mul_mul_mul_comm (w z.1) _ (w z.2), integral_const_mul, ν.correlate]
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  simp only [hs, hpair] at h
  rw [← h.tsum_eq]
  simpa only [sub_self, spinCorrelation_zero, mul_one, sq, w] using
    h.summable.le_tsum (x, x) (fun z _ =>
      mul_nonneg (mul_nonneg (hw _) (hw _)) (ν.spinCorrelation_nonneg _))

/-- The Gaussian takes the value one at the origin of every lattice. -/
theorem gaussian_secondMoment_lower (ν : CriticalState) {a : ℝ} (ha : 0 < a) :
    a ^ 6 ≤ ∫ σ, (rawMagnetization a σ gaussianProbe.test) ^ 2 ∂ν.val.toMeasure := by
  simpa [gaussianProbe_apply, latticePoint, ← pow_mul] using
    singleSite_le_secondMoment ν ha gaussianProbe.test gaussianProbe.nonnegative 0

/-- Evaluating the strong-dual sum gives precisely the Atlas cell series. -/
theorem hasSum_cellMagnetization {a : ℝ} (ha : 0 < a) (σ : SpinConfiguration) (f : RealTest) :
    HasSum (cellMagnetization a σ f) (rawMagnetization a σ f) :=
  hasSum_apply ((isMagnetizationAtMesh ha).1 σ) f

/-- The two definitions use exactly the same standard deviation. -/
theorem rootSecondMoment_eq (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) : rootSecondMoment ν a p.test = normalization ν p a := by
  simp only [rootSecondMoment, normalization, (hasSum_cellMagnetization ha _ _).tsum_eq]

/-- The lattice embedding used by the common tangent meets the full Atlas
normalization predicate at every positive real mesh. -/
theorem varianceNormalized (ν : CriticalState) :
    ConstructiveQFT.Model.Ising3D.VarianceNormalizedSubsequentialLimit.IsVarianceNormalized
      ν.val gaussianProbe.test (normalizedMagnetization ν.val gaussianProbe) := by
  refine ⟨gaussianProbe_apply, fun a ha => ?_⟩
  have hpos : 0 < normalization ν.val gaussianProbe a :=
    Real.sqrt_pos.mpr ((pow_pos ha 6).trans_le (gaussian_secondMoment_lower ν ha))
  rw [rootSecondMoment_eq ν.val gaussianProbe ha]
  refine ⟨?_, hpos, (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2,
    fun σ f => ?_⟩
  · simp only [(hasSum_cellMagnetization ha _ _).tsum_eq]
    have hc : Continuous (fun σ => rawMagnetization a σ gaussianProbe.test) :=
      (continuous_eval_const _).comp (continuous_rawMagnetization ha)
    exact (hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  · change HasSum _ (normalization ν.val gaussianProbe a *
      ((normalization ν.val gaussianProbe a)⁻¹ * rawMagnetization a σ f))
    rw [mul_inv_cancel_left₀ hpos.ne']
    exact hasSum_cellMagnetization ha σ f

end AtlasTangent
end
