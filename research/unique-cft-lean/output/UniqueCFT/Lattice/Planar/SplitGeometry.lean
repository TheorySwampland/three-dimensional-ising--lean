module

public import UniqueCFT.Entropy.TypeI.Annulus
public import UniqueCFT.Lattice.Planar.Cover

/-! Three windows for a local split. The two inner updates share their
buffer, while each reference window avoids the other update core. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Set

structure SplitGeometry (U V : Set ℂ) where
  i : Patch
  j : Patch
  k : Patch
  inner : closure U ⊆ i.core
  middle : closure i.window ⊆ k.core
  outer : closure k.window ⊆ V
  core : j.core = k.core \ closure i.window
  window : j.window = k.window \ closure i.core

end UniqueCFT.Entropy.Planar
end
