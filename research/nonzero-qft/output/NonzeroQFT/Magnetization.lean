module

public import NonzeroQFT.MagnetizationContinuity
public import NonzeroQFT.MagnetizationDecay
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The pinned lattice magnetization exists as a continuous random tempered distribution at
every positive mesh. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The finite lattice sums converge uniformly over the spin configuration in the strong
Schwartz-dual topology. -/
theorem tendstoUniformly_spinAtom {a : ℝ} (ha : 0 < a) :
    TendstoUniformly (fun t σ => ∑ x ∈ t, spinAtom a σ x) (rawMagnetization a) Filter.atTop := by
  obtain ⟨w, p, hw, hp, hw0, hb⟩ := exists_spinAtom_bound ha
  exact tendstoUniformly_spinAtom_of_bound w p hw hp hw0 hb

/-- The map from lattice spins to the signed Dirac sum is continuous in the strong dual. -/
theorem continuous_rawMagnetization {a : ℝ} (ha : 0 < a) :
    Continuous (rawMagnetization a) := by
  obtain ⟨w, p, hw, hp, hw0, hb⟩ := exists_spinAtom_bound ha
  exact continuous_rawMagnetization_of_bound w p hw hp hw0 hb

/-- Every positive cutoff satisfies both parts of the pinned magnetization predicate. -/
theorem isMagnetizationAtMesh {a : ℝ} (ha : 0 < a) : IsMagnetizationAtMesh a := by
  obtain ⟨w, p, hw, hp, hw0, hb⟩ := exists_spinAtom_bound ha
  exact ⟨hasSum_spinAtom_of_bound w p hw hp hw0 hb, (continuous_rawMagnetization ha).measurable⟩

/-- Evaluation against a test gives the ordinary signed lattice sum. -/
theorem rawMagnetization_apply_eq_tsum {a : ℝ} (ha : 0 < a) (σ : SpinConfiguration)
    (f : RealTest) :
    rawMagnetization a σ f = ∑' x, (a ^ 3 * spinValue σ x) * f (latticePoint a x) :=
  (hasSum_apply ((isMagnetizationAtMesh ha).1 σ) f).tsum_eq.symm

/-- Absolute summability of a Schwartz test sampled on a fixed positive mesh. -/
theorem summable_norm_latticePoint {a : ℝ} (ha : 0 < a) (f : RealTest) :
    Summable (fun x : Site => ‖f (latticePoint a x)‖) := by
  have h := (hasSum_apply ((isMagnetizationAtMesh ha).1 (fun _ => true)) f).summable
  change Summable (fun x => (a ^ 3 * (if true then 1 else -1 : ℝ)) * f (latticePoint a x)) at h
  simp only [ite_true, mul_one] at h
  exact ((summable_mul_left_iff (pow_ne_zero 3 ha.ne')).mp h).norm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
