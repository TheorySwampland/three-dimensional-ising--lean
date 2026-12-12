module

public import AtlasTangent.ClipBound
public import AtlasTangent.CompactCluster
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Extend the decorrelation of bounded products to arbitrary real Schwartz
factors. Each block can include repeated or overlapping smearings. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom
open MeasureTheory Filter
open scoped Topology

variable {μ : FieldLaw} {M : MomentDistribution} {n m : ℕ} {B : ℝ}

private theorem clipCov_eq (f : Fin n → RealTest) (g : Fin m → RealTest) (v : Point 2) :
    clippedMomentCovariance μ B f g v =
      clipMean μ B (Fin.append f (fun i => (g i).compSubConstCLM ℝ v)) -
      clipMean μ B f * clipMean μ B (fun i => (g i).compSubConstCLM ℝ v) := by
  simp only [clippedMomentCovariance, clipMean, clippedFieldProduct, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right]

/-- The same control of differences works everywhere, even when the second
family is translated by a vector going to infinity. -/
private theorem clipCov_sub_le (hr : RepresentsFieldMoments μ M) (hB : 0 ≤ B)
    {q : Seminorm ℝ RealTest}
    (hq : ∀ (f : RealTest) (v : Point 2), (∫ ω, |ω (f.compSubConstCLM ℝ v)| ∂μ.toMeasure) ≤ q f)
    (f f' : Fin n → RealTest) (g g' : Fin m → RealTest) (v : Point 2) :
    let x := ∑ i, q (f i - f' i)
    let y := ∑ j, q (g j - g' j)
    |clippedMomentCovariance μ B f g v - clippedMomentCovariance μ B f' g' v| ≤
      B ^ (n+m-1) * (x+y) + (B ^ (n-1) * x * B ^ m + B ^ n * (B ^ (m-1) * y)) := by
  let gv := fun i => (g i).compSubConstCLM ℝ v
  let gv' := fun i => (g' i).compSubConstCLM ℝ v
  let e := fun i => q (f i - f' i)
  let d := fun j => q (g j - g' j)
  have hf (i) : (∫ ω, |ω (f i - f' i)| ∂μ.toMeasure) ≤ e i := by
    have h : (f i - f' i).compSubConstCLM ℝ (0 : Point 2) = f i - f' i := by
      ext x
      simp
    simpa only [h] using hq (f i - f' i) 0
  have hg (i) : (∫ ω, |ω (gv i - gv' i)| ∂μ.toMeasure) ≤ d i := by
    simpa only [map_sub] using hq (g i - g' i) v
  have hfg := clipMean_sub_le hr hB (Fin.append f gv) (Fin.append f' gv') (Fin.append e d)
    (fun i => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simpa only [Fin.append_left] using hf k
      · simpa only [Fin.append_right] using hg k)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hfg
  have hprod (a b c d : ℝ) : |a * b - c * d| ≤ |a - c| * |b| + |c| * |b - d| := by
    rw [show a*b - c*d = (a-c)*b + c*(b-d) by ring]
    simpa only [abs_mul] using abs_add_le ((a-c)*b) (c*(b-d))
  dsimp only
  rw [clipCov_eq, clipCov_eq, sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add hfg ((hprod _ _ _ _).trans (add_le_add ?_ ?_)))
  · exact mul_le_mul (clipMean_sub_le hr hB f f' e hf) (clipMean_le hB gv) (abs_nonneg _)
      ((abs_nonneg _).trans (clipMean_sub_le hr hB f f' e hf))
  · exact mul_le_mul (clipMean_le hB f') (clipMean_sub_le hr hB gv gv' d hg)
      (abs_nonneg _) (by positivity)

private theorem dense_compact (n : ℕ) :
    Dense {f : Fin n → RealTest | ∀ i, HasCompactSupport (f i : Point 2 → ℝ)} := by
  refine (dense_pi (α := fun _ : Fin n => RealTest)
      (s := fun _ => {f : RealTest | HasCompactSupport (f : Point 2 → ℝ)})
      Set.univ (fun _ _ => SchwartzMap.dense_hasCompactSupport)).mono ?_
  exact fun _ h i => h i (Set.mem_univ _)

/-- Density applies to the whole family over the translation parameter,
since the bound on the approximation error is independent of it. -/
theorem clipCluster {ν : CriticalState} {N : ℕ → ℕ}
    (ht : IsProbeTangent ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (hm : ProbeMomentsConverge ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (hd : SelectedPointwiseDecay ν N)
    (hr : RepresentsFieldMoments μ M) (he : IsEuclideanInvariant M)
    (hB : 0 ≤ B) (f : Fin n → RealTest) (g : Fin m → RealTest) :
    Tendsto (clippedMomentCovariance μ B f g) (cocompact (Point 2)) (𝓝 0) := by
  obtain ⟨q, hq, hshift⟩ := exists_shift_bound (ν := ν) ht.1.1 hm hr he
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
    exact (clipCov_sub_le hr hB hshift x.1 y.1 x.2 y.2 v).trans_lt hy
  exact ((dense_compact n).prod (dense_compact m)).induction
    (P := fun x => Tendsto (fun v => F v x) (cocompact (Point 2)) (𝓝 0))
    (fun x hx => compactClipCluster ht hd hB x.1 x.2 hx.1 hx.2)
    (heq.isClosed_setOfPred_tendsto continuous_const) (f, g)

end AtlasTangent
end
