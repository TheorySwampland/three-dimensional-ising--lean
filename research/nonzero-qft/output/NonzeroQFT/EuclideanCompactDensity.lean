module

public import NonzeroQFT.EuclideanCutoff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Extension of cutoff symmetry limits from compactly supported joint tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

/-- On a positive mesh the weighted estimate extends a symmetry limit from any dense
set of tests to the entire joint Schwartz space in positive arity. -/
theorem WeightedCorrelationGrowth.tendsto_cutoff_defect_of_dense
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    (hw : WeightedCorrelationGrowth ν p a) (ha : ∀ j, 0 < a j) {n : ℕ} (hn : 0 < n)
    (R : Test 2 n →L[ℂ] Test 2 n) {s : Set (Test 2 n)} (hs : Dense s)
    (hconv : ∀ f ∈ s, Tendsto (fun j => cutoffJointMoment ν p (a j) n (R f) -
      cutoffJointMoment ν p (a j) n f) atTop (𝓝 0)) (f : Test 2 n) :
    Tendsto (fun j => cutoffJointMoment ν p (a j) n (R f) -
      cutoffJointMoment ν p (a j) n f) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb0, hbound⟩ := hw.exists_continuous_cutoff_bound ha hn
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hbound
  let N (j : ℕ) := cutoffJointMomentLinear ν p (ha (j + J)) n
  let L (j : ℕ) := (N j).comp R.toLinearMap - N j
  have heq : Equicontinuous fun j g => L j g := by
    apply equicontinuous_of_continuous_norm_bound L (b := fun g => b (R g) + b g)
      ((hb.comp R.continuous).add hb) (by simp [hb0])
    intro j g
    exact (norm_sub_le _ _).trans <| add_le_add (hJ _ (Nat.le_add_left J j) (R g))
      (hJ _ (Nat.le_add_left J j) g)
  have hall : ∀ g, Tendsto (fun j => L j g) atTop (𝓝 0) :=
    hs.induction (fun g hg => (tendsto_add_atTop_iff_nat J).mpr (hconv g hg))
      (heq.isClosed_setOfPred_tendsto continuous_const)
  exact (tendsto_add_atTop_iff_nat J).mp (hall f)

/-- Vanishing cutoff symmetry defect on compactly supported tests implies its
vanishing on all tests. In arity zero every test has compact support. -/
theorem WeightedCorrelationGrowth.tendsto_cutoff_defect_of_compact
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    (hw : WeightedCorrelationGrowth ν p a) (ha : ∀ j, 0 < a j) {n : ℕ}
    (R : Test 2 n →L[ℂ] Test 2 n)
    (hcompact : ∀ f : Test 2 n, HasCompactSupport f →
      Tendsto (fun j => cutoffJointMoment ν p (a j) n (R f) -
        cutoffJointMoment ν p (a j) n f) atTop (𝓝 0)) (f : Test 2 n) :
    Tendsto (fun j => cutoffJointMoment ν p (a j) n (R f) -
      cutoffJointMoment ν p (a j) n f) atTop (𝓝 0) := by
  cases n with
  | zero => exact hcompact f (HasCompactSupport.of_compactSpace _)
  | succ n =>
    exact hw.tendsto_cutoff_defect_of_dense ha (Nat.succ_pos n) R
      SchwartzMap.dense_hasCompactSupport hcompact f

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
