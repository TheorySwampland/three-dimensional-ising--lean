module

public import UniqueCFT.Lattice.Narrow.Family
public import UniqueCFT.Entropy.Planar.System
public import UniqueCFT.Entropy.Transfer.GermField

/-! The common planar geometry for the germ, resampling operators,
local comparisons, and matrix approximation. Boundaries are allowed
to be covered by an arbitrary rectifiable curve. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Set Bornology Narrow

/-- The updated open core and its open reference window. Both are
bounded and the core has a positive buffer inside the window. -/
structure Patch where
  core : Set ℂ
  window : Set ℂ
  nonempty : core.Nonempty
  open_core : IsOpen core
  open_window : IsOpen window
  bounded : IsBounded window
  buffer : closure core ⊆ window
  core_cover : CurveCover (frontier core)
  window_cover : CurveCover (frontier window)

namespace Patch

variable (p : Patch)

theorem inside : p.core ⊆ p.window := subset_closure.trans p.buffer

theorem bounded_core : IsBounded p.core := p.bounded.subset p.inside

theorem window_nonempty : p.window.Nonempty := p.nonempty.mono p.inside

theorem compact_core : IsCompact (closure p.core) := p.bounded_core.isCompact_closure

theorem compact_window : IsCompact (closure p.window) := p.bounded.isCompact_closure

def ring : Set ℂ := p.window \ p.core

theorem ring_inside : p.ring ⊆ p.window := sdiff_subset

theorem ring_outside : p.ring ⊆ p.coreᶜ := fun _ hx => hx.2

end Patch
end UniqueCFT.Entropy.Planar
end
