module

public import UniqueCFT.Analysis.Signed.Convergence
public import UniqueCFT.Analysis.Signed.Vector
public import UniqueCFT.Analysis.Signed.Ratio
public import UniqueCFT.Entropy.Kosaki.ComplexVector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# A complex matrix element compared with a real magnetic probe

The inner product is linear in its second entry. Thus the varying
outer reading is conjugated and the coefficient multiplies the inner
magnetic vector without conjugation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open MeasureTheory Filter Entropy.Kosaki
open scoped InnerProductSpace ComplexConjugate

variable {Ω : Type*} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {C D : ℝ}
    {w y : Lp ℂ 2 P} {g j : Lp ℝ 2 P}

omit [IsProbabilityMeasure P] in
theorem ComplexReading.conjugate {F : Ω → ℂ} (h : ComplexReading P m F) :
    ComplexReading P m (fun ω => conj (F ω)) :=
  ⟨Complex.continuous_conj.comp_aestronglyMeasurable h.measurable,
    h.integrable.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      h.integrable.aestronglyMeasurable) (.of_forall fun ω => (Complex.norm_conj (F ω)).le)⟩

omit [IsProbabilityMeasure P] in
theorem integral_complex_pair (w y : Lp ℂ 2 P) :
    (∫ ω, w ω * conj (y ω) ∂P) = ⟪y,w⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun ω => by simp only [RCLike.inner_apply])

omit [IsProbabilityMeasure P] in
theorem integral_probe (w : Lp ℂ 2 P) (j : Lp ℝ 2 P) :
    (∫ ω, w ω * (j ω : ℂ) ∂P) = ⟪complexVector j,w⟫_ℂ := by
  rw [← integral_complex_pair]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp j] with ω h
  simp only [complexVector, h, Complex.ofRealCLM_apply, Complex.conj_ofReal]

omit [IsProbabilityMeasure P] in
theorem integral_real_complex (g : Lp ℝ 2 P) (y : Lp ℂ 2 P) :
    (∫ ω, (g ω : ℂ) * conj (y ω) ∂P) = ⟪y,complexVector g⟫_ℂ := by
  rw [← integral_complex_pair]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp g] with ω h
  simp only [complexVector, h, Complex.ofRealCLM_apply]

def probeRatio (w : Lp ℂ 2 P) (g j : Lp ℝ 2 P) :=
  ⟪complexVector j,w⟫_ℂ / (⟪g,j⟫_ℝ : ℂ)

theorem Estimate.vector_ratio (h : Estimate P m n C D)
    (hw : w ∈ lpMeas ℂ ℂ m 2 P) (hg : g ∈ lpMeas ℝ ℝ m 2 P)
    (hy : y ∈ lpMeas ℂ ℂ n 2 P) (hj : j ∈ lpMeas ℝ ℝ n 2 P)
    (hw₀ : (∫ ω, w ω ∂P) = 0) (hg₀ : (∫ ω, g ω ∂P) = 0)
    (hp : 0 < ⟪g,j⟫_ℝ) (hd : 0 ≤ D) :
    ‖⟪y,w⟫_ℂ - probeRatio w g j * ⟪y,complexVector g⟫_ℂ‖ ≤
      4 * D * ‖w‖ * ‖g‖ * ‖y‖ * ‖j‖ / ⟪g,j⟫_ℝ := by
  have h' := h.complex_ratio (ComplexReading.of_vector hw) (Reading.of_vector hg)
    (ComplexReading.of_vector hy).conjugate (Reading.of_vector hj)
    hw₀ hg₀ (by rwa [integral_product]) hd
  have hc : complexSize P (fun ω => conj (y ω)) = complexSize P y := by
    simp only [complexSize, Complex.norm_conj]
  rw [integral_complex_pair, integral_probe, integral_real_complex, integral_product, hc] at h'
  refine h'.trans (div_le_div_of_nonneg_right ?_ hp.le)
  have hw' := complexSize_le_norm w
  have hy' := complexSize_le_norm y
  have hg' := size_le_norm g
  have hj' := size_le_norm j
  have hw'' := complexSize_nonneg P w
  have hy'' := complexSize_nonneg P y
  have hg'' := size_nonneg P g
  have hj'' := size_nonneg P j
  gcongr

end UniqueCFT.Signed
end
