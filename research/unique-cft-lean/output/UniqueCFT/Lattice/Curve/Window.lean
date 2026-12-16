module

public import UniqueCFT.Lattice.Curve.Reverse
public import UniqueCFT.Lattice.Planar.SeamLimit

/-! Bounded open pieces with rectifiable interfaces. Each measured
comparison uses a common record and three full quantum pieces. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Narrow Bornology

structure Region (A : Set ℂ) : Prop where
  isOpen : IsOpen A
  bounded : IsBounded A
  curve : CurveCover (frontier A)

variable {A B P U V T : Set ℂ}

theorem Region.window (h : Region A) : Window A := ⟨h.isOpen.measurableSet,h.bounded⟩

theorem Region.empty : Region ∅ :=
  ⟨isOpen_empty,isBounded_empty,by rw [frontier_empty]; exact CurveCover.empty⟩

theorem Region.union (h : Region A) (k : Region B) : Region (A ∪ B) :=
  ⟨h.isOpen.union k.isOpen,h.bounded.union k.bounded,cover_union h.curve k.curve⟩

theorem Region.remove (h : Region A) (k : Region B) : Region (A \ closure B) :=
  ⟨h.isOpen.sdiff isClosed_closure,h.bounded.subset sdiff_subset,
    h.curve.frontier_diff (k.curve.mono frontier_closure_subset)⟩

theorem Region.windows (h : Region A) (hu : Region U) (hv : Region V)
    (ha : Disjoint A U) (hb : Disjoint A V) (hd : Disjoint U V) : Windows A U V :=
  ⟨h.isOpen,hu.isOpen,hv.isOpen,h.bounded,hu.bounded,hv.bounded,ha,hb,hd⟩

structure RecordedWindows (P B U V : Set ℂ) : Prop where
  prior : Region P
  base : Region B
  left : Region U
  right : Region V
  disjoint : Disjoint P (B ∪ U ∪ V)
  base_left : Disjoint B U
  base_right : Disjoint B V
  gap : Disjoint U V

namespace RecordedWindows

theorem windows (h : RecordedWindows P B U V) : Windows B U V :=
  h.base.windows h.left h.right h.base_left h.base_right h.gap

theorem prior_base (h : RecordedWindows P B U V) : Disjoint P B :=
  h.disjoint.mono_right (subset_union_left.trans subset_union_left)

theorem prior_left (h : RecordedWindows P B U V) : Disjoint P U :=
  h.disjoint.mono_right (subset_union_right.trans subset_union_left)

theorem prior_right (h : RecordedWindows P B U V) : Disjoint P V :=
  h.disjoint.mono_right subset_union_right

theorem symm (h : RecordedWindows P B U V) : RecordedWindows P B V U :=
  ⟨h.prior,h.base,h.right,h.left,by rw [union_right_comm]; exact h.disjoint,
    h.base_right,h.base_left,h.gap.symm⟩

theorem left_prior (h : RecordedWindows P B U V) : Disjoint (P ∪ U) (B ∪ V) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h.prior_base,h.prior_right⟩,
    disjoint_union_right.mpr ⟨h.base_left.symm,h.gap⟩⟩

theorem right_free (h : RecordedWindows P B U V) : Disjoint (B ∪ U) V :=
  disjoint_union_left.mpr ⟨h.base_right,h.gap⟩

end RecordedWindows
end UniqueCFT.Entropy.Sweep.Curve
