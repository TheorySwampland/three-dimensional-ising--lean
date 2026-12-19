module

public import StressTensor.IsingIII.DoubleCone.Window.Local

/-! Zero extension through the boundary of an open set. The compact
set containing the nonzero values lies entirely in the open set. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Window

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology ContDiff

variable {P S : Set (Point 2)} {F : Point 2 → ℝ}

theorem indicator_tsupport (hc : IsCompact S) (hs : ∀ y ∈ P, F y ≠ 0 → y ∈ S) :
    tsupport (P.indicator F) ⊆ S := by
  apply closure_minimal _ hc.isClosed
  rw [Set.support_indicator]
  exact fun y hy => hs y hy.1 hy.2

theorem indicator_compact (hc : IsCompact S) (hs : ∀ y ∈ P, F y ≠ 0 → y ∈ S) :
    HasCompactSupport (P.indicator F) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (indicator_tsupport hc hs)

theorem indicator_smooth (hp : IsOpen P) (hd : ContDiffOn ℝ ∞ F P)
    (hc : IsCompact S) (hi : S ⊆ P) (hs : ∀ y ∈ P, F y ≠ 0 → y ∈ S) :
    ContDiff ℝ ∞ (P.indicator F) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y ∈ P
  · apply (hd.contDiffAt (hp.mem_nhds hy)).congr_of_eventuallyEq
    filter_upwards [hp.mem_nhds hy] with z hz
    exact Set.indicator_of_mem hz _
  have hn : y ∉ tsupport (P.indicator F) := fun h => hy (hi (indicator_tsupport hc hs h))
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

/-- The extension agrees with F on the open set and is identically zero
on a neighborhood of every point outside it. -/
def extend (hp : IsOpen P) (hd : ContDiffOn ℝ ∞ F P)
    (hc : IsCompact S) (hi : S ⊆ P) (hs : ∀ y ∈ P, F y ≠ 0 → y ∈ S) : RealTest :=
  (indicator_compact hc hs).toSchwartzMap (indicator_smooth hp hd hc hi hs)

theorem extend_apply (hp : IsOpen P) (hd : ContDiffOn ℝ ∞ F P)
    (hc : IsCompact S) (hi : S ⊆ P) (hs : ∀ y ∈ P, F y ≠ 0 → y ∈ S)
    {y : Point 2} (hy : y ∈ P) : extend hp hd hc hi hs y = F y :=
  Set.indicator_of_mem hy _

theorem extend_support (hp : IsOpen P) (hd : ContDiffOn ℝ ∞ F P)
    (hc : IsCompact S) (hi : S ⊆ P) (hs : ∀ y ∈ P, F y ≠ 0 → y ∈ S) :
    tsupport ⇑(extend hp hd hc hi hs) ⊆ S :=
  indicator_tsupport hc hs

theorem extend_local (hp : IsOpen P) (hd : ContDiffOn ℝ ∞ F P)
    (hc : IsCompact S) (hi : S ⊆ P) (hs : ∀ y ∈ P, F y ≠ 0 → y ∈ S) :
    Local P (extend hp hd hc hi hs) :=
  ⟨indicator_compact hc hs, (extend_support hp hd hc hi hs).trans hi⟩

end StressTensor.IsingIII.DoubleCone.Window
end
