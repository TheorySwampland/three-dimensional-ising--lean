module

public import StressTensor.IsingIII.DoubleCone.Window.Extension

/-! Transport of compact tests by a local change of coordinates. Only
continuity of the forward map is required to control the support. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Window

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology ContDiff

/-- The chart and its inverse on the two open regions. -/
structure Transport (O P : Set (Point 2)) (g j : Point 2 → Point 2) : Prop where
  openSource : IsOpen O
  openTarget : IsOpen P
  maps : Set.MapsTo g O P
  invMaps : Set.MapsTo j P O
  left : Set.LeftInvOn j g O
  right : Set.LeftInvOn g j P
  cont : ContinuousOn g O
  smoothInv : ContDiffOn ℝ ∞ j P

variable {O P : Set (Point 2)} {g j : Point 2 → Point 2}
    {a : Point 2 → ℝ} {f : RealTest}

namespace Transport

variable (t : Transport O P g j)

include t

theorem compact_image (hf : Local O f) : IsCompact (g '' tsupport ⇑f) :=
  hf.1.isCompact.image_of_continuousOn (t.cont.mono hf.2)

theorem image_subset (hf : Local O f) : g '' tsupport ⇑f ⊆ P := by
  rintro _ ⟨x, hx, rfl⟩
  exact t.maps (hf.2 hx)

theorem support_image (a : Point 2 → ℝ) (f : RealTest) (y : Point 2) (hy : y ∈ P)
    (hn : a y * f (j y) ≠ 0) : y ∈ g '' tsupport ⇑f :=
  ⟨j y, subset_tsupport _ (right_ne_zero_of_mul hn), t.right hy⟩

/-- Weighted pushforward on the target region, extended by zero elsewhere. -/
def push (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f) : RealTest :=
  extend t.openTarget (ha.mul (f.smooth'.comp_contDiffOn t.smoothInv))
    (t.compact_image hf) (t.image_subset hf) (t.support_image a f)

theorem push_apply (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f)
    {y : Point 2} (hy : y ∈ P) : t.push ha hf y = a y * f (j y) :=
  Set.indicator_of_mem hy (fun z => a z * f (j z))

theorem push_image (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f)
    {x : Point 2} (hx : x ∈ O) : t.push ha hf (g x) = a (g x) * f x := by
  rw [t.push_apply ha hf (t.maps hx), t.left hx]

theorem push_support (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f) :
    tsupport ⇑(t.push ha hf) ⊆ g '' tsupport ⇑f :=
  indicator_tsupport (t.compact_image hf) (t.support_image a f)

theorem push_local (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f) : Local P (t.push ha hf) :=
  ⟨indicator_compact (t.compact_image hf) (t.support_image a f),
    (t.push_support ha hf).trans (t.image_subset hf)⟩

theorem push_outside (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f)
    {y : Point 2} (hy : y ∉ P) : t.push ha hf y = 0 :=
  (t.push_local ha hf).eq_zero hy

theorem exists_push (ha : ContDiffOn ℝ ∞ a P) (hf : Local O f) :
    ∃! F : RealTest, Local P F ∧ ∀ y ∈ P, F y = a y * f (j y) := by
  refine ⟨t.push ha hf, ⟨t.push_local ha hf, fun _ hy => t.push_apply ha hf hy⟩, ?_⟩
  intro F hF
  exact hF.1.ext (t.push_local ha hf) fun y hy => (hF.2 y hy).trans (t.push_apply ha hf hy).symm

end Transport

end StressTensor.IsingIII.DoubleCone.Window
end
