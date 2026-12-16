module

public import ConstructiveQFT.Model.Ising3D.Definition
public import NonzeroQFT.HermiteCompactness
import all AtlasTangent.ClipDensity
import NonGaussianQFT.Sliding.Actual
import NonzeroQFT.CurrentStep
import NonzeroQFT.HankelPacket
import NonzeroQFT.Moment
import NonzeroQFT.MomentWeighted
import NonzeroQFT.OS
import NonzeroQFT.OSWeightedLimit
import NonzeroQFT.SelectionSusceptibility
import NonzeroQFT.WickGrowth
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Polynomial clustering for every reciprocal-mesh tangent

The sliding infrared estimate gives decay along all increasing radii. Only
stationarity of mixed moments is used to make the approximation errors
uniform under translations, so this step precedes any proof of rotation
invariance or fourth-order strictness.
-/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw} {M : MomentDistribution}

private theorem stationary_power (hT : TranslationInvariantMoments μ)
    (k : ℕ) (f : RealTest) (v : Point 2) :
    (∫ ω : TemperedField, (ω (f.compSubConstCLM ℝ v)) ^ k ∂μ.toMeasure) =
      ∫ ω : TemperedField, (ω f) ^ k ∂μ.toMeasure := by
  simpa only [mixedMoment, Fin.prod_const, shiftProbe] using hT k (fun _ => f) v

/-- The single-test estimate of `AtlasTangent.ClipBound` with only translation
invariance of the second moment. -/
private theorem stationary_shift_bound
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    (hr : RepresentsFieldMoments μ M) (hT : TranslationInvariantMoments μ) :
    ∃ q : Seminorm ℝ RealTest, Continuous q ∧ ∀ (f : RealTest) (v : Point 2),
      (∫ ω, |ω (f.compSubConstCLM ℝ v)| ∂μ.toMeasure) ≤ q f := by
  obtain ⟨q, hq, h⟩ := ν.exists_probeFieldLaw_secondMoment_seminorm
  refine ⟨q, hq, fun f v => ?_⟩
  have hb : (∫ ω, (ω f)^2 ∂μ.toMeasure) ≤ (q f)^2 := by
    have hl := (hm 2 (fun _ => f)).2.2
    simp only [mixedMoment, Fin.prod_const] at hl
    exact le_of_tendsto hl (.of_forall fun j =>
      (h _ (Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))) (isMagnetizationAtMesh (ht.1.1 j)) f).2)
  let g := f.compSubConstCLM ℝ v
  have hmem : MemLp (fun ω : TemperedField => |ω g|) 2 μ.toMeasure := by
    refine (memLp_two_iff_integrable_sq (continuous_eval_const g).abs.measurable.aestronglyMeasurable).mpr ?_
    simpa only [sq_abs] using integrable_eval_pow hr g 2
  have hv := variance_nonneg (fun ω : TemperedField => |ω g|) μ.toMeasure
  rw [variance_eq_sub hmem] at hv
  simp only [Pi.pow_apply, sq_abs, g, stationary_power hT] at hv
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq ((sub_nonneg.mp hv).trans hb) (apply_nonneg q f))

/-- Extend clipped covariance decay from compact probes using the
translation-uniform modulus from `AtlasTangent.ClipDensity`. -/
private theorem stationary_clip_cluster {n m : ℕ} {B : ℝ}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    (hd : SelectedPointwiseDecay ν N)
    (hr : RepresentsFieldMoments μ M) (hT : TranslationInvariantMoments μ)
    (hB : 0 ≤ B) (f : Fin n → RealTest) (g : Fin m → RealTest) :
    Tendsto (clippedMomentCovariance μ B f g) (cocompact (Point 2)) (𝓝 0) := by
  obtain ⟨q, hq, hshift⟩ := stationary_shift_bound ht hm hr hT
  let F (v : Point 2) (x : (Fin n → RealTest) × (Fin m → RealTest)) :=
    clippedMomentCovariance μ B x.1 x.2 v
  have heq : Equicontinuous F := by
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    let E (y : (Fin n → RealTest) × (Fin m → RealTest)) :=
      let a := ∑ i, q (x.1 i - y.1 i)
      let b := ∑ j, q (x.2 j - y.2 j)
      B ^ (n+m-1) * (a+b) + (B ^ (n-1) * a * B ^ m + B ^ n * (B ^ (m-1) * b))
    have hc : Continuous E := by unfold E; fun_prop
    filter_upwards [(hc.tendsto x).eventually_lt_const (show E x < ε by simpa [E] using hε)]
      with y hy v
    rw [Real.dist_eq]
    exact (AtlasTangent.clipCov_sub_le hr hB hshift x.1 y.1 x.2 y.2 v).trans_lt hy
  exact ((AtlasTangent.dense_compact n).prod (AtlasTangent.dense_compact m)).induction
    (P := fun x => Tendsto (fun v => F v x) (cocompact (Point 2)) (𝓝 0))
    (fun x hx => AtlasTangent.compactClipCluster ht hd hB x.1 x.2 hx.1 hx.2)
    (heq.isClosed_setOfPred_tendsto continuous_const) (f, g)

/-- The error of clipping the field factors only involves single-test even
moments. The estimate follows `NonzeroQFT.OSClusterUnclip`. -/
private theorem stationary_unclip (hrep : RepresentsFieldMoments μ M)
    (hT : TranslationInvariantMoments μ)
    {n m : ℕ} (f : Fin n → RealTest) (g : Fin m → RealTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, 1 ≤ B → ∀ v : Point 2,
      |mixedMomentCovariance μ f g v - clippedMomentCovariance μ B f g v| ≤ C / B := by
  let Dx := clippingMomentBound μ f
  let Dy := clippingMomentBound μ g
  let Dxy := clippingMomentBound μ (Fin.append f g)
  let mx := mixedMoment μ f
  let my := mixedMoment μ g
  have hx0 : 0 ≤ Dx := clippingMomentBound_nonneg μ f
  have hy0 : 0 ≤ Dy := clippingMomentBound_nonneg μ g
  have hxy0 : 0 ≤ Dxy := clippingMomentBound_nonneg μ (Fin.append f g)
  refine ⟨Dxy + Dx * |my| + (|mx| + Dx) * Dy, by positivity, ?_⟩
  intro B hB v
  let gv := fun i => (g i).compSubConstCLM ℝ v
  let xy := mixedMoment μ (Fin.append f gv)
  let cx := ∫ ω, clippedFieldProduct B f ω ∂μ.toMeasure
  let cy := ∫ ω, clippedFieldProduct B gv ω ∂μ.toMeasure
  let cxy := ∫ ω, clippedFieldProduct B (Fin.append f gv) ω ∂μ.toMeasure
  have hmy : mixedMoment μ gv = my := hT m g v
  have h₁ : |mx - cx| ≤ Dx / B := abs_mixedMoment_sub_clipped_le hrep f hB
  have h₂ : |my - cy| ≤ Dy / B := by
    have h := abs_mixedMoment_sub_clipped_le hrep gv hB
    rw [hmy] at h
    simpa only [clippingMomentBound, gv, Dy, stationary_power hT] using h
  have h₃ : |xy - cxy| ≤ Dxy / B := by
    have h := abs_mixedMoment_sub_clipped_le hrep (Fin.append f gv) hB
    simpa only [xy, cxy, Dxy, clippingMomentBound, gv, Fin.sum_univ_add,
      Fin.append_left, Fin.append_right, stationary_power hT] using h
  have hcx : |cx| ≤ |mx| + Dx := by
    calc
      |cx| = |mx - (mx - cx)| := by ring_nf
      _ ≤ |mx| + |mx - cx| := abs_sub _ _
      _ ≤ _ := add_le_add le_rfl (h₁.trans (div_le_self hx0 hB))
  have hcv : clippedMomentCovariance μ B f g v = cxy - cx * cy := by
    simp only [clippedMomentCovariance, cxy, cx, cy, gv, clippedFieldProduct,
      Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have hmv : mixedMomentCovariance μ f g v = xy - mx * my := by
    change xy - mx * mixedMoment μ gv = _
    rw [hmy]
  rw [hcv, hmv, show (xy - mx * my) - (cxy - cx * cy) =
    (xy - cxy) - ((mx - cx) * my + cx * (my - cy)) by ring]
  calc
    _ ≤ |xy - cxy| + (|mx - cx| * |my| + |cx| * |my - cy|) := by
      simpa only [abs_mul] using (abs_sub _ _).trans
        (add_le_add le_rfl (abs_add_le ((mx - cx) * my) (cx * (my - cy))))
    _ ≤ Dxy / B + ((Dx / B) * |my| + (|mx| + Dx) * (Dy / B)) :=
      add_le_add h₃ (add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
        (mul_le_mul hcx h₂ (abs_nonneg _) (by positivity)))
    _ = _ := by ring

/-- Take the clipping threshold large first and the translation large second. -/
private theorem stationary_covariance_zero
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    (hd : SelectedPointwiseDecay ν N) (hr : RepresentsFieldMoments μ M)
    (hT : TranslationInvariantMoments μ)
    {n m : ℕ} (f : Fin n → RealTest) (g : Fin m → RealTest) :
    Tendsto (mixedMomentCovariance μ f g) (cocompact (Point 2)) (𝓝 0) := by
  obtain ⟨C, _, herr⟩ := stationary_unclip hr hT f g
  have hC : Tendsto (fun B : ℝ => C / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B, hB, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hC.eventually_lt_const (half_pos hε))).exists
  have hl := stationary_clip_cluster ht hm hd hr hT (zero_le_one.trans hB) f g
  filter_upwards [Metric.tendsto_nhds.mp hl (ε / 2) (half_pos hε)] with v hv
  apply lt_of_le_of_lt (dist_triangle _ (clippedMomentCovariance μ B f g v) _)
  rw [Real.dist_eq (mixedMomentCovariance _ _ _ _)]
  exact (add_lt_add ((herr B hB v).trans_lt hsmall) hv).trans_eq (add_halves ε)

/-- A product of two monomials is a single mixed moment. -/
private theorem mixedMoment_append {n m : ℕ} (f : Fin n → RealTest) (g : Fin m → RealTest) :
    mixedMoment μ (Fin.append f g) =
      ∫ ω, (∏ i, ω (f i)) * ∏ j, ω (g j) ∂μ.toMeasure := by
  simp only [mixedMoment, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Polynomial clustering for every selection-probe tangent on diverging
positive integer radii. The estimate holds in all spacetime directions. -/
private theorem polynomialCluster_of_diverging (hN : Tendsto N atTop atTop) (hp : ∀ j, 0 < N j)
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    ConstructiveQFT.Model.Ising3D.PolynomialCluster μ := by
  have hd := ν.selectionSlidingInfrared.selectedPointwiseDecay ν.boxAverageBound hN
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hT := translationInvariantMoments_of_tangent ν selectionProbe ht.1 hw hm
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
  have hr := hconv.representsFieldMoments hle
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hm
  intro n m f g h hh
  have hshift (v : Point 2) : h v = fun i => shiftProbe v (g i) :=
    funext fun i => SchwartzMap.ext (hh v i)
  have hlim := (stationary_covariance_zero ht hm hd hr hT f g).add_const
    (mixedMoment μ f * mixedMoment μ g)
  rw [zero_add] at hlim
  refine hlim.congr fun v => ?_
  rw [hshift, ← mixedMoment_append]
  change mixedMoment μ (Fin.append f (fun i => shiftProbe v (g i))) -
    mixedMoment μ f * mixedMoment μ (fun i => shiftProbe v (g i)) + _ = _
  rw [hT m g v, sub_add_cancel]

/-- Clustering needs only the fixed probe tangent. The mesh condition forces the
radii to diverge, and the weighted Wick bound supplies moment convergence. -/
theorem polynomialCluster_of_tangent
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) :
    ConstructiveQFT.Model.Ising3D.PolynomialCluster μ := by
  have hp (j) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have ha : Tendsto (inverseScale N) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.1.2, .of_forall ht.1.1⟩
  have hN : Tendsto N atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    simpa only [Function.comp_def, inverseScale, inv_inv] using tendsto_inv_nhdsGT_zero.comp ha
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  exact polynomialCluster_of_diverging hN hp ht
    (ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1))

/-- The increasing-radius form for use together with the other tangent estimates. -/
theorem universalPolynomialCluster (hN : StrictMono N) (hp : ∀ j, 0 < N j)
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    ConstructiveQFT.Model.Ising3D.PolynomialCluster μ :=
  polynomialCluster_of_diverging hN.tendsto_atTop hp ht hm

end IsingI
end
