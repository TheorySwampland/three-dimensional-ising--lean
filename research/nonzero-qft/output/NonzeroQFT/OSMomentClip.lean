module

public import NonzeroQFT.OSClip
public import NonzeroQFT.OSClusterDomination
public import NonzeroQFT.OSMicroscopicCluster

/-! Removing coordinatewise clipping uniformly under independent translations of real tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter ConstructiveQFT.OsterwalderSchraderAxiom
open scoped Topology

private theorem abs_prod_sub_clip {n : ℕ} (x : Fin n → ℝ) {B : ℝ} (hB : 1 ≤ B) :
    |(∏ i, x i) - ∏ i, cutoffClip B (x i)| ≤ (2 * ∑ i, (x i) ^ (2 * (n + 1))) / B := by
  have hpos : 0 < B := by linarith
  have heven (t : ℝ) : 0 ≤ t ^ (2 * (n + 1)) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  by_cases hall : ∀ i, |x i| ≤ B
  · simp only [fun i => cutoffClip_eq_self (hall i), sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => heven _)) hpos.le
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    ⟨j, Finset.mem_univ _⟩
  have hlarge := hj.trans_le (hmax j (Finset.mem_univ _))
  have hone : 1 ≤ |x i| := hB.trans hlarge.le
  have hleft : |∏ k, x k| ≤ |x i| ^ n := by
    rw [Finset.abs_prod, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax
  have hright : |∏ k, cutoffClip B (x k)| ≤ |x i| ^ n := by
    rw [Finset.abs_prod, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun k hk => (abs_cutoffClip_le_abs hpos.le _).trans (hmax k hk))
  have htri := (abs_sub _ _).trans (add_le_add hleft hright)
  apply (le_div_iff₀ hpos).2
  calc
    _ ≤ (|x i| ^ n + |x i| ^ n) * |x i| :=
      mul_le_mul htri hlarge.le hpos.le (by positivity)
    _ = 2 * |x i| ^ (n + 1) := by rw [pow_succ]; ring
    _ ≤ 2 * |x i| ^ (2 * (n + 1)) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (show n + 1 ≤ 2 * (n + 1) by omega)) (by norm_num)
    _ = 2 * (x i) ^ (2 * (n + 1)) := by rw [pow_mul, pow_mul, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => heven (x j)) hi)
      (by norm_num)

private theorem integrable_clipped (μ : FieldLaw) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (f : Fin n → RealTest) : Integrable (clippedFieldProduct B f) μ.toMeasure :=
  (integrable_const (B ^ n)).mono' (continuous_clippedFieldProduct B f).measurable.aestronglyMeasurable
    (Eventually.of_forall fun ω => abs_clippedFieldProduct_le hB f ω)

/-- A sum of single-test even moments bounds the error of clipping every insertion.
It remains constant when any component is translated. -/
def clippingMomentBound (μ : FieldLaw) {n : ℕ} (f : Fin n → RealTest) : ℝ :=
  2 * ∑ i, ∫ ω : TemperedField, (ω (f i)) ^ (2 * (n + 1)) ∂μ.toMeasure

theorem clippingMomentBound_nonneg (μ : FieldLaw) {n : ℕ} (f : Fin n → RealTest) :
    0 ≤ clippingMomentBound μ f := by
  unfold clippingMomentBound
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => ?_)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem abs_mixedMoment_sub_clipped_le {μ : FieldLaw} {M : MomentDistribution}
    (hrep : RepresentsFieldMoments μ M) {n : ℕ} (f : Fin n → RealTest) {B : ℝ} (hB : 1 ≤ B) :
    |mixedMoment μ f - ∫ ω, clippedFieldProduct B f ω ∂μ.toMeasure| ≤ clippingMomentBound μ f / B := by
  let k := 2 * (n + 1)
  have hi (i) := integrable_eval_pow hrep (f i) k
  have hs : Integrable (fun ω : TemperedField => ∑ i, (ω (f i)) ^ k) μ.toMeasure :=
    integrable_finsetSum _ fun i _ => hi i
  rw [mixedMoment, ← integral_sub (hrep n f).1 (integrable_clipped μ (by linarith) f)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ ω : TemperedField, (2 * ∑ i, (ω (f i)) ^ k) / B ∂μ.toMeasure :=
      integral_mono ((hrep n f).1.sub (integrable_clipped μ (by linarith) f)).abs
        ((hs.const_mul 2).div_const B) (fun ω => abs_prod_sub_clip (fun i => ω (f i)) hB)
    _ = _ := by rw [integral_div, integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]; rfl

theorem clippingMomentBound_translate {μ : FieldLaw} {M : MomentDistribution}
    (hrep : RepresentsFieldMoments μ M) (heuc : IsEuclideanInvariant M)
    {n : ℕ} (f : Fin n → RealTest) (v : Fin n → Point 2) :
    clippingMomentBound μ (fun i => (f i).compSubConstCLM ℝ (v i)) = clippingMomentBound μ f := by
  unfold clippingMomentBound
  simp only [integral_pow_translate hrep heuc]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
