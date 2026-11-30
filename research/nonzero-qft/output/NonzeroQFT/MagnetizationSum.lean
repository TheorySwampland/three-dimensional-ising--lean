module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Strong-dual convergence of lattice fields dominated by a summable weight. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped Topology

/-- A common summable bound in one test seminorm makes every finite tail small,
uniformly in the parameter for the strong-dual topology. -/
theorem temperedField_uniform_tail_of_bound {ι X : Type*} (v : X → ι → TemperedField)
    (w : ι → ℝ) (p : Seminorm ℝ RealTest)
    (hw : Summable w) (hp : Continuous p) (hw0 : ∀ x, 0 ≤ w x)
    (hb : ∀ u x (f : RealTest), ‖v u x f‖ ≤ w x * p f) :
    ∀ U ∈ 𝓝 (0 : TemperedField), ∃ s : Finset ι, ∀ t, Disjoint t s →
      ∀ u, ∑ x ∈ t, v u x ∈ U := by
  intro U hU
  obtain ⟨⟨B, ε⟩, ⟨hB, hε⟩, hsub⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball).mem_iff.mp hU
  obtain ⟨C, _, hC⟩ :=
    (PolynormableSpace.withSeminorms ℝ RealTest).isVonNBounded_iff_seminorm_bounded.mp hB ⟨p, hp⟩
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (hw.mul_right C) ε hε
  refine ⟨s, fun t ht σ => hsub ?_⟩
  intro f hf
  rw [Metric.mem_ball, dist_zero_right, sum_apply]
  calc
    ‖∑ x ∈ t, (v σ x) f‖ ≤ ∑ x ∈ t, w x * C :=
      norm_sum_le_of_le _ fun x _ => (hb σ x f).trans (mul_le_mul_of_nonneg_left (hC f hf).le (hw0 x))
    _ ≤ ‖∑ x ∈ t, w x * C‖ := Real.le_norm_self _
    _ < ε := hs t ht

/-- Outside a single finite lattice set, every finite spin sum is small on bounded
families of tests, uniformly over the spin configuration. -/
theorem spinAtom_uniform_tail_of_bound {a : ℝ} (w : Site → ℝ) (p : Seminorm ℝ RealTest)
    (hw : Summable w) (hp : Continuous p) (hw0 : ∀ x, 0 ≤ w x)
    (hb : ∀ σ x (f : RealTest), ‖spinAtom a σ x f‖ ≤ w x * p f) :
    ∀ U ∈ 𝓝 (0 : TemperedField), ∃ s : Finset Site, ∀ t, Disjoint t s →
      ∀ σ, ∑ x ∈ t, spinAtom a σ x ∈ U :=
  temperedField_uniform_tail_of_bound (spinAtom a) w p hw hp hw0 hb

/-- A single continuous test seminorm and a summable lattice weight suffice for the
strong-dual sum defining the raw field. -/
theorem hasSum_spinAtom_of_bound {a : ℝ} (w : Site → ℝ) (p : Seminorm ℝ RealTest)
    (hw : Summable w) (hp : Continuous p) (hw0 : ∀ x, 0 ≤ w x)
    (hb : ∀ σ x (f : RealTest), ‖spinAtom a σ x f‖ ≤ w x * p f) (σ : SpinConfiguration) :
    HasSum (spinAtom a σ) (rawMagnetization a σ) := by
  apply Summable.hasSum
  refine summable_iff_vanishing.mpr fun U hU => ?_
  obtain ⟨s, hs⟩ := spinAtom_uniform_tail_of_bound w p hw hp hw0 hb U hU
  exact ⟨s, fun t ht => hs t ht σ⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
