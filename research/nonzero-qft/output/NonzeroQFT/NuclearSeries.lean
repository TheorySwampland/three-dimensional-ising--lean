module

public import NonzeroQFT.MagnetizationSum
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Series of tempered distributions with coefficients in the countable unit cube. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped Topology

/-- The countable product of real intervals `[-1, 1]`, with its product topology. -/
abbrev unitCube := ℕ → Set.Icc (-1 : ℝ) 1

/-- The distributions are bounded by summable multiples of one continuous test seminorm. -/
def HasSummableSeminormBound (c : ℕ → TemperedField) : Prop :=
  ∃ w : ℕ → ℝ, ∃ p : Seminorm ℝ RealTest, Summable w ∧ Continuous p ∧
    (∀ n, 0 ≤ w n) ∧ ∀ n f, ‖c n f‖ ≤ w n * p f

/-- The strong-dual series with coefficients in the closed unit interval. -/
noncomputable def cubeSeries (c : ℕ → TemperedField) (u : unitCube) : TemperedField :=
  ∑' n, (u n : ℝ) • c n

/-- The series converges uniformly in the coefficient cube for the strong-dual topology. -/
theorem hasSumUniformly_cubeSeries {c : ℕ → TemperedField} (hc : HasSummableSeminormBound c) :
    HasSumUniformly (fun n (u : unitCube) => (u n : ℝ) • c n) (cubeSeries c) := by
  obtain ⟨w, p, hw, hp, hw0, hc⟩ := hc
  let v (u : unitCube) (n : ℕ) : TemperedField := (u n : ℝ) • c n
  have hb (u : unitCube) (n : ℕ) (f : RealTest) : ‖v u n f‖ ≤ w n * p f := by
    have hu : ‖(u n : ℝ)‖ ≤ 1 := abs_le.mpr (u n).property
    change ‖(u n : ℝ) * c n f‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hc n f)
  have htail := temperedField_uniform_tail_of_bound v w p hw hp hw0 hb
  apply SummableUniformly.hasSumUniformly
  refine summable_iff_vanishing.mpr fun U hU => ?_
  obtain ⟨V, hV, hsub⟩ := UniformFun.hasBasis_nhds_zero.mem_iff.mp hU
  obtain ⟨s, hs⟩ := htail V hV
  refine ⟨s, fun t ht => hsub ?_⟩
  intro u
  change (∑ n ∈ t, fun u => v u n) u ∈ V
  simpa only [Finset.sum_apply] using hs t ht u

/-- Every choice of coefficients has the indicated strong-dual sum. -/
theorem hasSum_cubeSeries {c : ℕ → TemperedField} (hc : HasSummableSeminormBound c) (u : unitCube) :
    HasSum (fun n => (u n : ℝ) • c n) (cubeSeries c u) :=
  (hasSumUniformly_cubeSeries hc).hasSum

/-- Continuity in the product topology of the coefficient cube. -/
theorem continuous_cubeSeries {c : ℕ → TemperedField} (hc : HasSummableSeminormBound c) :
    Continuous (cubeSeries c) :=
  (hasSumUniformly_cubeSeries hc).tendstoUniformly.continuous <| Frequently.of_forall fun t =>
    continuous_finsetSum t fun n _ =>
      (show Continuous (fun u : unitCube => (u n : ℝ)) from
        continuous_subtypeVal.comp (continuous_apply n)).smul continuous_const

end ConstructiveQFT.Model.Ising3D.ScalingLimit
