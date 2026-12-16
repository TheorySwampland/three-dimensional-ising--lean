module

public import UniqueCFT.Lattice.Loop.Splice.Wall
public import UniqueCFT.Lattice.Collar.Levels

/-! A single family of two-wing enlargements. A common parameter
increases both pure unions and all choices of retained portions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart
open Geometry.Collar.Band (levels)

structure Series (g : Bend) (r b L c : ℝ) where
  pos : 0 < c
  small : 4*c < r
  δ : ℝ → ℝ
  wall : ∀ ρ, ρ ∈ levels c → Wall g r b L ρ (δ ρ)
  grow : ∀ ρ hρ σ hσ, ρ < σ → ∀ i : Bool,
    ∀ z ∈ closure (ball 0 r ∪ (if i then (wall ρ hρ).V else (wall ρ hρ).U)),
      ((r+ρ)/(r+σ)) • z ∈
        interior (closure (ball 0 r ∪ (if i then (wall σ hσ).V else (wall σ hσ).U)))
  first : ∀ ρ hρ, head g r b ⊆ (wall ρ hρ).U
  second : ∀ ρ hρ, tail g r b L ⊆ (wall ρ hρ).V
  front : ∀ ρ hρ, (wall ρ hρ).U ⊆ Geometry.Collar.Chart.front r (2*b) (2*curvature) 1
  back : ∀ ρ hρ, (wall ρ hρ).V ⊆ rear r (2*b) (2*curvature)

end UniqueCFT.Entropy.Sweep.Splice
end
