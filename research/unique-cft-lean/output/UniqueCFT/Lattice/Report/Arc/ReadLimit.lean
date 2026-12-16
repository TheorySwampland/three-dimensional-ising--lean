module

public import UniqueCFT.Lattice.Report.Arc.Commutator
public import UniqueCFT.Lattice.Report.Null.Extension

/-! Passing an error controlled in all real seminorms through a
continuous marker readout. Only finitely many real components of the
coefficient algebra are used at a time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null Filter TensorProduct
open scoped Topology TensorProduct

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H]

local instance (priority := high) readLimitSpace (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

theorem read_limit {L : Local B Y →ₗ[B] Mark B H} (hL : ScalarRead L)
    {f : ℕ → Local B Y}
    (hf : ∀ l : B →ₗ[ℝ] ℝ, ∀ p : ℕ,
      Tendsto (fun j => gauge p (coefficient l (f j))) atTop (𝓝 0))
    (l : Mark B H →ₗ[ℝ] ℝ) : Tendsto (fun j => l (L (f j))) atTop (𝓝 0) := by
  have ht (u : B →ₗ[ℝ] ℝ) : Tendsto (fun j => coefficient u (f j)) atTop (𝓝 0) := by
    rw [(local_withSeminorms Y).tendsto_nhds]
    intro p ε hε
    filter_upwards [(hf u p).eventually_lt_const hε] with j hj
    rwa [sub_zero]
  let b := Module.finBasis ℝ B
  have hu (i) : Tendsto (fun j => l (L (b i ⊗ₜ[ℝ] coefficient (b.coord i) (f j))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,tmul_zero,map_zero] using
      ((hL (b i) l).tendsto 0).comp (ht (b.coord i))
  have hs := tendsto_finsetSum Finset.univ (fun i _ => hu i)
  simpa only [← map_sum,reassemble,Finset.sum_const_zero] using hs

end UniqueCFT.Report.Arc
end
