module

public import NonzeroQFT.OSClusterUnclip
public import NonzeroQFT.SelectionInput
import all NonzeroQFT.OSCutoffClip
import all NonzeroQFT.OSMomentClip
import NonzeroQFT.SelectionBlockSum
import NonzeroQFT.Magnetization
import Mathlib.Probability.Moments.Variance

/-! A single Schwartz seminorm controls the approximation error in each
factor, uniformly under translations of that factor. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {μ : FieldLaw} {M : MomentDistribution}

/-- The reciprocal-mesh second-moment bound passes to the tangent. Translation
invariance of the moments removes the shift before the seminorm is applied. -/
theorem exists_shift_bound {ν : CriticalState} {N : ℕ → ℕ}
    (ha : ∀ j, 0 < (N j : ℝ)⁻¹)
    (hm : ProbeMomentsConverge ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (hr : RepresentsFieldMoments μ M) (he : IsEuclideanInvariant M) :
    ∃ q : Seminorm ℝ RealTest, Continuous q ∧ ∀ (f : RealTest) (v : Point 2),
      (∫ ω, |ω (f.compSubConstCLM ℝ v)| ∂μ.toMeasure) ≤ q f := by
  obtain ⟨q, hq, h⟩ := ν.exists_probeFieldLaw_secondMoment_seminorm
  refine ⟨q, hq, fun f v => ?_⟩
  have hb : (∫ ω, (ω f)^2 ∂μ.toMeasure) ≤ (q f)^2 := by
    have ht := (hm 2 (fun _ => f)).2.2
    simp only [mixedMoment, Fin.prod_const] at ht
    exact le_of_tendsto ht (.of_forall fun j =>
      (h _ (Nat.cast_pos.mp (inv_pos.mp (ha j))) (isMagnetizationAtMesh (ha j)) f).2)
  let g := f.compSubConstCLM ℝ v
  have hmem : MemLp (fun ω : TemperedField => |ω g|) 2 μ.toMeasure := by
    refine (memLp_two_iff_integrable_sq (continuous_eval_const g).abs.measurable.aestronglyMeasurable).mpr ?_
    simpa only [sq_abs] using integrable_eval_pow hr g 2
  have hv := variance_nonneg (fun ω : TemperedField => |ω g|) μ.toMeasure
  rw [variance_eq_sub hmem] at hv
  simp only [Pi.pow_apply, sq_abs, g, integral_pow_translate hr he] at hv
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq ((sub_nonneg.mp hv).trans hb) (apply_nonneg q f))

/-- A clipped joint moment. The empty word has expectation one. -/
def clipMean (μ : FieldLaw) (B : ℝ) {n : ℕ} (f : Fin n → RealTest) : ℝ :=
  ∫ ω, clippedFieldProduct B f ω ∂μ.toMeasure

theorem clipMean_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : Fin n → RealTest) :
    |clipMean μ B f| ≤ B ^ n := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (integrable_clipped μ hB f).abs (integrable_const (B ^ n))
    (fun ω => abs_clippedFieldProduct_le hB f ω)

/-- The product estimate also applies when the two words have already been
translated. The numbers e i bound the mean absolute differences. -/
theorem clipMean_sub_le (hr : RepresentsFieldMoments μ M)
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (f g : Fin n → RealTest) (e : Fin n → ℝ)
    (h : ∀ i, (∫ ω, |ω (f i - g i)| ∂μ.toMeasure) ≤ e i) :
    |clipMean μ B f - clipMean μ B g| ≤ B ^ (n - 1) * ∑ i, e i := by
  have hi (i : Fin n) : Integrable (fun ω : TemperedField => |ω (f i - g i)|) μ.toMeasure := by
    simpa only [pow_one] using (integrable_eval_pow hr (f i - g i) 1).abs
  unfold clipMean
  rw [← integral_sub (integrable_clipped μ hB f) (integrable_clipped μ hB g)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ ω, B ^ (n - 1) * ∑ i, |ω (f i - g i)| ∂μ.toMeasure := by
      refine integral_mono ((integrable_clipped μ hB f).sub (integrable_clipped μ hB g)).abs
        ((integrable_finsetSum _ fun i _ => hi i).const_mul _) fun ω => ?_
      apply (abs_prod_sub_prod_le hB n (fun i => cutoffClip B (ω (f i)))
        (fun i => cutoffClip B (ω (g i))) (fun _ => abs_cutoffClip_le hB _)
        (fun _ => abs_cutoffClip_le hB _)).trans
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      rw [map_sub]
      exact abs_cutoffClip_sub_le B _ _
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

end AtlasTangent
end
