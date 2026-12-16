module

public import UniqueCFT.Entropy.Pulse.Variation.Shape
public import UniqueCFT.Entropy.Pulse.RailArm
public import UniqueCFT.Geometry.Pulse.Slice

/-! One graph in the original coordinates through the two new seams,
the initial and final rims, and the two fixed semicircles at the cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse PulseWord Set

structure StationGraph {R h τ k : ℝ} (s : Speed R h τ k) (l p r : Path)
    (i : Rails (2*R) (duration h (l++p++r))) (f : Slice) : Prop where
  upper : ∀ x, (R-i.g x,x,R) ∈ f.graph
  lower : ∀ x, (R-i.k x,x,-R) ∈ f.graph
  left : ∀ u ∈ Icc (-R) R, rim R false u ∈ f.graph
  right : ∀ u ∈ Icc (-R) R, cap R true (duration h (l++p++r)) 0 0 u ∈ f.graph
  start : ∀ u ∈ Icc (-R) R, transport h τ k l (rim R false u) ∈ f.graph
  finish : ∀ u ∈ Icc (-R) R, transport h τ k (l++p) (rim R true u) ∈ f.graph

end UniqueCFT.Entropy.Pulse.Variation
end
