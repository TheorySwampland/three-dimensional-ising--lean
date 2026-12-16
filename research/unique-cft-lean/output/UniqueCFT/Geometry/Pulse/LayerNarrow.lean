module

public import UniqueCFT.Geometry.Pulse.LayerSingle

/-! A single pulse lift with a prescribed clearance relative to its
width. The width also has a separate absolute upper bound. -/

@[expose] public section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set

structure Narrow (L β W P : ℝ) (f g : ℝ → ℝ) : Prop extends Single L β f g where
  room : ∃ x₀ c w : ℝ, 0 < w ∧ w ≤ W ∧
    (∀ x, |x-x₀| ≤ P*w → x ∈ Ioo 0 L ∧ f x = c) ∧
    (∀ x, g x ≠ f x → |x-x₀| ≤ w/64)

end UniqueCFT.Geometry.Pulse.Layer
