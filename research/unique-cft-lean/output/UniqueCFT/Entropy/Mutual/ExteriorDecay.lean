module

public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Vanishing mutual information between a fixed finite region and
the exterior of a growing finite buffer, expressed using finite entropies. -/

@[expose] public section
namespace UniqueCFT.Entropy

open Filter
open scoped Topology

def ExteriorDecay {ι : Type*} [DecidableEq ι] (S : Finset ι → ℝ) : Prop :=
  ∀ s, Tendsto (fun t : Finset ι => S s + S t - S (t \ s)) atTop (𝓝 0)

end UniqueCFT.Entropy
