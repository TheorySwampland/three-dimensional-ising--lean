module

public import UniqueCFT.Lattice.Report.Spatial.Table
public import UniqueCFT.Lattice.Report.Null.Relabel

/-! A rigid symmetry of the selected reporting protocol gives
the same permutation of tables in the finite resampling problem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Action

open QFTModel.Ising3D Null
open scoped Classical

variable {G Y : Type} [Group G] [Fintype G] (D : Action G)
    (φ : G →* Equiv.Perm Y) (g : G)

def relabel : Relabel Y where
  site := (D.motion g).site
  letter := φ g
  additive := (D.motion g).site_add
  box_iff m := D.box_stable m g
  cell_iff := (D.motion g).cell

theorem relabel_table : (D.relabel φ g).table = D.transport φ g := rfl

theorem relabel_reading : (D.relabel φ g).reading = D.reading φ g := rfl

theorem relabel_inversion (hg : D.motion g = inversion) :
    (D.relabel φ g).reading = tableInvert (φ g) := by
  apply LinearMap.ext
  intro f
  refine Subtype.ext (funext fun x => ?_)
  rw [relabel_reading,D.reading_apply,transport,hg]
  rfl

end UniqueCFT.Report.Spatial.Action
end
