module

public import UniqueCFT.Lattice.Curve.Window

/-! An additional region may be read as a classical record, kept as a
quantum wing, or restored to the condition. The open sets and their
separation are checked before making this choice. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set

structure Addition (P B U V T : Set ℂ) : Prop where
  current : RecordedWindows P B U V
  extra : Region T
  separate : Disjoint T (P ∪ B ∪ U ∪ V)

namespace Addition

variable {P B U V T : Set ℂ} (h : Addition P B U V T)

include h

theorem prior : Disjoint T P :=
  h.separate.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))

theorem base : Disjoint T B :=
  h.separate.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))

theorem left : Disjoint T U :=
  h.separate.mono_right (subset_union_right.trans subset_union_left)

theorem right : Disjoint T V :=
  h.separate.mono_right subset_union_right

theorem final : RecordedWindows P B (U ∪ T) V :=
  ⟨h.current.prior,h.current.base,h.current.left.union h.extra,h.current.right,
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨h.current.prior_base,
      disjoint_union_right.mpr ⟨h.current.prior_left,h.prior.symm⟩⟩,h.current.prior_right⟩,
    disjoint_union_right.mpr ⟨h.current.base_left,h.base.symm⟩,h.current.base_right,
    disjoint_union_left.mpr ⟨h.current.gap,h.right⟩⟩

theorem mark : RecordedWindows P B T V :=
  ⟨h.current.prior,h.current.base,h.extra,h.current.right,
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨h.current.prior_base,h.prior.symm⟩,h.current.prior_right⟩,
    h.base.symm,h.current.base_right,h.right⟩

theorem recorded : RecordedWindows (P ∪ T) B U V :=
  ⟨h.current.prior.union h.extra,h.current.base,h.current.left,h.current.right,
    disjoint_union_left.mpr ⟨h.current.disjoint,disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨h.base,h.left⟩,h.right⟩⟩,h.current.base_left,
    h.current.base_right,h.current.gap⟩

theorem after : RecordedWindows P (B ∪ U) T V :=
  ⟨h.current.prior,h.current.base.union h.current.left,h.extra,h.current.right,
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨h.current.disjoint.mono_right subset_union_left,h.prior.symm⟩,h.current.prior_right⟩,
    disjoint_union_left.mpr ⟨h.base.symm,h.left.symm⟩,h.current.right_free,h.right⟩

theorem nearWindow : Windows P T (B ∪ U) :=
  h.current.prior.windows h.extra (h.current.base.union h.current.left)
    h.prior.symm (h.current.disjoint.mono_right subset_union_left)
    (disjoint_union_right.mpr ⟨h.base,h.left⟩)

theorem totalWindow : Windows P T (B ∪ U ∪ V) :=
  h.current.prior.windows h.extra ((h.current.base.union h.current.left).union h.current.right)
    h.prior.symm h.current.disjoint
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨h.base,h.left⟩,h.right⟩)

end Addition
end UniqueCFT.Entropy.Sweep.Curve
