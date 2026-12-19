module

public import StressTensor.IsingIII.RadialSpin.Odd.Density.Product
import UniqueCFT.Analysis.HarmonicProfile

/-! A finite configuration in an open set gives an ambient magnetic
product local to that set at every sufficiently small positive radius.
This applies also to the empty configuration. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Density

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {n : ℕ} {U : Set (Point 2)} {y : Config 2 n}

theorem eventually_insideAt (hU : IsOpen U) (hy : ∀ i, y i ∈ U) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, insideAt (y i) s ⊆ U := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hy i))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with s hs x hx
  apply he
  rw [Metric.mem_ball, dist_eq_norm]
  exact (UniqueCFT.norm_le_euclidean_radius (x - y i)).trans_lt (lt_trans hx hs)

theorem eventually_magneticProduct_local (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {u : Space μ} (hu : Mode hs Δ u)
    (hU : IsOpen U) (hy : ∀ i, y i ∈ U) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), magneticProduct hμ hs u hu y s ∈ localSpace μ U := by
  filter_upwards [self_mem_nhdsWithin, eventually_insideAt hU hy] with s hs' h
  exact magneticProduct_local hμ hs hu hs' h

end StressTensor.IsingIII.RadialSpin.Odd.Density
