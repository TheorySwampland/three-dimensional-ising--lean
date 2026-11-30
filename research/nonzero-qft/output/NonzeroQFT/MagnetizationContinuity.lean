module

public import NonzeroQFT.MagnetizationSum
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Continuity of the finite-cutoff spin field for the strong Schwartz-dual topology. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped Topology

/-- A single atom only depends on the spin at its site, a discrete coordinate. -/
theorem continuous_spinAtom (a : ℝ) (x : Site) :
    Continuous (fun σ => spinAtom a σ x) := by
  let d : Bool → TemperedField := fun b =>
    (a ^ 3 * (if b then 1 else -1 : ℝ)) •
    (BoundedContinuousFunction.evalCLM ℝ (latticePoint a x)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ _ ℝ)
  exact (continuous_of_discreteTopology (f := d)).comp (continuous_apply x)

/-- The summable envelope makes the convergence uniform in the entire spin configuration,
including for strong-dual neighborhoods indexed by bounded sets of Schwartz tests. -/
theorem tendstoUniformly_spinAtom_of_bound {a : ℝ} (w : Site → ℝ) (p : Seminorm ℝ RealTest)
    (hw : Summable w) (hp : Continuous p) (hw0 : ∀ x, 0 ≤ w x)
    (hb : ∀ σ x (f : RealTest), ‖spinAtom a σ x f‖ ≤ w x * p f) :
    TendstoUniformly (fun t σ => ∑ x ∈ t, spinAtom a σ x) (rawMagnetization a) atTop := by
  intro u hu
  rw [uniformity_eq_comap_nhds_zero_swapped, mem_comap] at hu
  obtain ⟨U, hU, hsub⟩ := hu
  obtain ⟨V, hV, hclosed, hVU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨s, hs⟩ := spinAtom_uniform_tail_of_bound w p hw hp hw0 hb V hV
  filter_upwards [eventually_ge_atTop s] with t ht
  intro σ
  apply hsub
  apply hVU
  change rawMagnetization a σ - ∑ x ∈ t, spinAtom a σ x ∈ V
  have hlim := hasSum_spinAtom_of_bound w p hw hp hw0 hb σ
  apply hclosed.mem_of_tendsto (hlim.sub_const (∑ x ∈ t, spinAtom a σ x))
  filter_upwards [eventually_ge_atTop t] with r hr
  have heq := Finset.sum_sdiff (f := spinAtom a σ) hr
  change (∑ x ∈ r, spinAtom a σ x) - ∑ x ∈ t, spinAtom a σ x ∈ V
  rw [← heq, add_sub_cancel_right]
  exact hs (r \ t) (Finset.sdiff_disjoint.mono_right ht) σ

/-- A summable bound in a single Schwartz seminorm gives a continuous configuration
map into the strong dual. -/
theorem continuous_rawMagnetization_of_bound {a : ℝ} (w : Site → ℝ) (p : Seminorm ℝ RealTest)
    (hw : Summable w) (hp : Continuous p) (hw0 : ∀ x, 0 ≤ w x)
    (hb : ∀ σ x (f : RealTest), ‖spinAtom a σ x f‖ ≤ w x * p f) :
    Continuous (rawMagnetization a) :=
  (tendstoUniformly_spinAtom_of_bound w p hw hp hw0 hb).continuous <|
    Frequently.of_forall fun t => continuous_finsetSum t fun x _ => continuous_spinAtom a x

end ConstructiveQFT.Model.Ising3D.ScalingLimit
