module

public import UniqueCFT.Lattice.Strip.Window.Variation
public import UniqueCFT.Lattice.Strip.Window.OddsTable

/-! The variation estimate survives the large box limit for every
fixed pin pattern. The pins and observed blocks may overlap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Transfer

namespace Likelihood

variable {ι I : Type*} [DecidableEq ι] {ν : ProbabilityMeasure (ι → Bool)}
    {μ : I → ProbabilityMeasure (ι → Bool)} {l : Filter I}
    {E S T : Finset ι} (hc : CylinderConverges μ l ν)
include hc

theorem inter_tendsto (x : Pattern S) (y : Pattern T) :
    Tendsto (fun i => pair (μ i) S T x y) l (𝓝 (pair ν S T x y)) := by
  simpa only [pair, pinnedTable, cylinder_empty, Set.inter_univ] using
    tendsto_table hc (fun _ : ↥(∅ : Finset ι) => false) x y

theorem pinned_tendsto {p : Pattern E} (hp : weight ν p ≠ 0) :
    CylinderConverges (fun i => PinnedLaw (μ i) p) l (PinnedLaw ν p) := by
  intro S x
  have hw : Tendsto (fun i => weight (μ i) p) l (𝓝 (weight ν p)) := hc _ _
  rw [pinned_apply ν p hp]
  refine ((inter_tendsto hc p x).div hw hp).congr' ?_
  filter_upwards [hw.eventually_ne hp] with i hi
  exact (pinned_apply (μ i) p hi (cylinder x)).symm

theorem variation_tendsto (S T : Finset ι) :
    Tendsto (fun i => variation (μ i) S T) l (𝓝 (variation ν S T)) := by
  refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_
  exact ((inter_tendsto hc x y).sub ((hc _ x).mul (hc _ y))).abs

theorem variation_le_of_boxes {p : Pattern E} (hp : weight ν p ≠ 0) {δ : ℝ}
    (h : ∀ᶠ i in l, variation (PinnedLaw (μ i) p) S T ≤ δ) [l.NeBot] :
    variation (PinnedLaw ν p) S T ≤ δ :=
  le_of_tendsto (variation_tendsto (pinned_tendsto hc hp) S T) h

end Likelihood

end UniqueCFT.StripWindow
end
