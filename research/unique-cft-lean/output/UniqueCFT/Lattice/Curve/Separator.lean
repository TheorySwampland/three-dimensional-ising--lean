module

public import UniqueCFT.Lattice.Curve.Decomposition
public import UniqueCFT.Geometry.Kelvin.Quadratic

/-! A separating level set may cross the free boundary of the
conditioning region at finitely many marked points. The local
coordinate is chosen independently at each crossing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Filter Geometry.Kelvin
open scoped Topology

def orientSide (b : Bool) (x : ℝ) := if b then x else -x

structure Separator (P B U V : Set ℂ) where
  count : ℕ
  s : ℂ → ℝ
  cont : Continuous s
  positive : ∀ z ∈ closure U, 0 < s z
  negative : ∀ z ∈ closure V, s z < 0
  seam : Set ℂ
  cover : Narrow.CurveCover seam
  p : Fin count → ℂ
  n : Fin count → ℂ
  distinct : Function.Injective p
  convex : ∀ i, ConvexAt B (p i) (n i)
  clear : ∀ i, p i ∉ closure (P ∪ U ∪ V)
  sign : ∀ i, ∃ b : Bool, ∀ᶠ z in 𝓝 (p i),
    (0 < s z ↔ 0 < orientSide b (rotation (straight (n i) (convex i).unit) (z - p i)).re) ∧
    (s z < 0 ↔ orientSide b (rotation (straight (n i) (convex i).unit) (z - p i)).re < 0)
  wall : ∀ z ∈ closure B, s z = 0 →
    z ∈ interior (P ∪ (U ∪ B) ∪ seam) ∨ ∃ i, z = p i

end UniqueCFT.Entropy.Sweep.Curve
end
