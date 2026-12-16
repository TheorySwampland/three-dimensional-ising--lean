module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import IsingI.Compose
import NonzeroQFT.Magnetization
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! Exact identities for changing a positive mesh. They hold before taking
limits and apply to every admissible normalization test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh)

/-- Dilation preserves both conditions on a normalization test. -/
def dilateProbe (p : NormalizationTest) (r : ℝ) (hr : 0 < r) : NormalizationTest where
  test := dilateTest r hr p.test
  nonnegative x := p.nonnegative (r • x)
  nonzero := by
    intro h
    apply p.nonzero
    ext x
    have hx := congrArg (fun f : RealTest => f (r⁻¹ • x)) h
    change p.test (r • r⁻¹ • x) = 0 at hx
    rw [smul_inv_smul₀ hr.ne'] at hx
    exact hx

/-- The factor r³ is the change in the cell volume. The argument follows
the raw-field identity in Ising I, now exposed for general probes. -/
theorem raw_dilate {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (σ : SpinConfiguration) (f : RealTest) :
    rawMagnetization (r * b) σ f = r ^ 3 * rawMagnetization b σ (dilateTest r hr f) := by
  have ha : IsMagnetizationAtMesh (r * b) := isMagnetizationAtMesh (mul_pos hr hb)
  have hb' : IsMagnetizationAtMesh b := isMagnetizationAtMesh hb
  refine (hasSum_apply (ha.1 σ) f).unique
    (((hasSum_apply (hb'.1 σ) (dilateTest r hr f)).mul_left (r ^ 3)).congr_fun ?_)
  intro x
  change ((r * b) ^ 3 * spinValue σ x) * f (latticePoint (r * b) x) =
    r ^ 3 * ((b ^ 3 * spinValue σ x) * f (r • latticePoint b x))
  have h : latticePoint (r * b) x = r • latticePoint b x := by
    ext i
    simp only [latticePoint, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h, mul_pow]
  ring

/-- Scaling the mesh is equivalent to dilating the probe in the old units. -/
theorem normalization_dilate (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationTest) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    normalization ν p (r * b) = r ^ 3 * normalization ν (dilateProbe p r hr) b := by
  unfold normalization
  simp only [raw_dilate hb hr, mul_pow, integral_const_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_pos hr 3).le, dilateProbe]

/-- Pointwise mesh identity for the variance-normalized field. Only the new
denominator needs to be nonzero, since the old one is never cancelled. -/
theorem normalizedMagnetization_dilate (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationTest) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hbr : 0 < normalization ν p (r * b)) (σ : SpinConfiguration) :
    (normalizedMagnetization ν p b σ).comp (dilateTest r hr) =
      (normalization ν p (r * b) / normalization ν p b / r ^ 3) •
        normalizedMagnetization ν p (r * b) σ := by
  ext f
  simp only [ContinuousLinearMap.comp_apply, normalizedMagnetization, smul_apply,
    smul_eq_mul, raw_dilate hb hr, div_eq_mul_inv]
  field_simp

/-- Full law under precomposition by a fixed dilation, before passing to
finite-dimensional marginals. -/
theorem normalizedFieldLaw_dilate (ν : CriticalState) (p : NormalizationTest)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hbr : 0 < normalization ν p (r * b)) :
    (normalizedFieldLaw ν p b).map (fun ω : TemperedField => ω.comp (dilateTest r hr)) =
      (normalizedFieldLaw ν p (r * b)).map (fun ω : TemperedField =>
        (normalization ν p (r * b) / normalization ν p b / r ^ 3) • ω) := by
  have hm (a : ℝ) (ha : 0 < a) : Measurable (normalizedMagnetization ν p a) := by
    have h : IsMagnetizationAtMesh a := isMagnetizationAtMesh ha
    exact (continuous_const_smul _).measurable.comp h.2
  apply ProbabilityMeasure.toMeasure_injective
  simp only [normalizedFieldLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (IsingI.continuous_comp_right _).measurable (hm b hb),
    Measure.map_map (continuous_const_smul _).measurable (hm _ (mul_pos hr hb))]
  exact congrArg (fun F => Measure.map F ν.val.toMeasure)
    (funext (normalizedMagnetization_dilate ν p hb hr hbr))

end UniqueCFT
end

