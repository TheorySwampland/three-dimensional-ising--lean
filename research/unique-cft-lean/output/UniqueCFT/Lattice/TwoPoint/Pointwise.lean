module

public import UniqueCFT.Analysis.Sampling
public import UniqueCFT.Lattice.TwoPoint.Axial
public import UniqueCFT.Lattice.TwoPoint.Continuity
import UniqueCFT.Lattice.TwoPoint.Test

/-! Passage from smeared moments to pointwise spin correlations. A
two-sided sampling criterion applies to arbitrary functions on moving
grids. The critical two-point function satisfies it by reflection positivity
and the axial comparisons. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Metric QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation
  translationSite)
open TwoPoint

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {x : Point 2}

/-- The microscopic spin correlation converges to the two-point kernel
along any approximating sequence of sites and any variance-normalized
weak limit. No dilation, power law or derivative bound is assumed. -/
theorem tendsto_lattice_two_point (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : x ≠ 0) {u : ℕ → Site}
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x)) :
    Tendsto (fun j => spinCorrelation ν (u j) / normalization ν p (a j) ^ 2)
      atTop (𝓝 (K 2 ![0, x])) := by
  apply tendsto_of_bracketing_samples (P := fun j => latticePoint (a j))
    (G := fun j y => spinCorrelation ν y / normalization ν p (a j) ^ 2) (x := x) (u := u)
  · exact fun _ _ => two_point_sample hμ hK hx
  intro s hs v hv
  have hm : IsVanishingMesh (a ∘ s) := ⟨fun j => hμ.1.1 (s j), hμ.1.2.comp hs⟩
  have ht : IsSubsequentialScalingLimit ν p (a ∘ s) μ := ⟨hm, hμ.2.comp hs⟩
  exact (axial_limit ht hK).increment hm hx (u := u ∘ s) (v := v) (hu.comp hs) hv

/-- The floor convention is one of the admissible choices of sites. -/
theorem tendsto_rounded_two_point (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : x ≠ 0)
    {v : ℕ → Point 2} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun j => spinCorrelation ν (translationSite (a j) (v j)) /
      normalization ν p (a j) ^ 2) atTop (𝓝 (K 2 ![0, x])) :=
  tendsto_lattice_two_point hμ hK hx (tendsto_round hμ.1 hv)

/-- The floor-sampled spin covariance converges locally uniformly away
from the diagonal. Both the directions and the radii can vary. -/
theorem locally_uniform_two_point (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    TendstoLocallyUniformlyOn
      (fun j x => spinCorrelation ν (translationSite (a j) x) / normalization ν p (a j) ^ 2)
      (fun x => K 2 ![0, x]) atTop {x | x ≠ 0} := by
  refine locally_uniform_of_converging_arguments
    (fun _ hx => (continuousAt_pair hK hx).continuousWithinAt) ?_
  intro x hx s hs v hv
  have hm : IsVanishingMesh (a ∘ s) := ⟨fun j => hμ.1.1 (s j), hμ.1.2.comp hs⟩
  have ht : IsSubsequentialScalingLimit ν p (a ∘ s) μ := ⟨hm, hμ.2.comp hs⟩
  exact tendsto_rounded_two_point ht hK hx hv

/-- The physical displacement of the axial floor approximation converges
to the indicated positive length, also for moving lengths. -/
theorem tendsto_floor_distance (ha : IsVanishingMesh a) {s : ℝ} (hs : 0 < s)
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun j => a j * (⌊v j / a j⌋₊ : ℝ)) atTop (𝓝 s) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun j => v j - a j) atTop (𝓝 s) by simpa using hv.sub ha.2) hv ?_ ?_
  · refine Eventually.of_forall fun j => ?_
    have h := (div_lt_iff₀' (ha.1 j)).mp (Nat.lt_floor_add_one (v j / a j))
    rw [mul_add, mul_one] at h
    exact (sub_lt_iff_lt_add.mpr h).le
  · filter_upwards [hv.eventually_const_lt hs] with j hj
    exact (le_div_iff₀' (ha.1 j)).mp (Nat.floor_le (div_nonneg hj.le (ha.1 j).le))

/-- Axial correlations at all positive macroscopic radii recover the
corresponding value of the limiting moment kernel. -/
theorem tendsto_axial_two_point (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {s : ℝ} (hs : 0 < s)
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun j => axialCorrelation ν ⌊v j / a j⌋₊ / normalization ν p (a j) ^ 2)
      atTop (𝓝 (K 2 ![0, Pi.single 0 s])) :=
  axial_limit hμ hK s hs _ (tendsto_floor_distance hμ.1 hs hv)

end UniqueCFT
end

