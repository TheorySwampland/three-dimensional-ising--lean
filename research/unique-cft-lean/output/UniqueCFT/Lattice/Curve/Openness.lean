module

public import UniqueCFT.Lattice.Curve.Region
public import UniqueCFT.Entropy.Curve.Lower

/-! Reversing an unrecorded comparison may put the condition on the
unbounded exterior. The two tested windows remain bounded. -/

@[expose] public section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Narrow Bornology

structure GeneralWindows (B U V : Set ℂ) : Prop where
  base : IsOpen B
  left : IsOpen U
  right : IsOpen V
  base_bound : IsBounded B ∨ IsBounded Bᶜ
  left_bound : IsBounded U
  right_bound : IsBounded V
  base_left : Disjoint B U
  base_right : Disjoint B V
  gap : Disjoint U V
  base_curve : CurveCover (frontier B)
  left_curve : CurveCover (frontier U)
  right_curve : CurveCover (frontier V)

variable {B U V : Set ℂ}

theorem GeneralWindows.symm (h : GeneralWindows B U V) : GeneralWindows B V U :=
  ⟨h.base,h.right,h.left,h.base_bound,h.right_bound,h.left_bound,
    h.base_right,h.base_left,h.gap.symm,h.base_curve,h.right_curve,h.left_curve⟩

theorem Windows.general (h : Windows B U V) (hb : CurveCover (frontier B))
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V)) : GeneralWindows B U V :=
  ⟨h.base,h.left,h.right,.inl h.base_bound,h.left_bound,h.right_bound,
    h.base_left,h.base_right,h.gap,hb,hu,hv⟩

theorem GeneralWindows.windows (h : GeneralWindows B U V) (hb : IsBounded B) :
    Windows B U V :=
  ⟨h.base,h.left,h.right,hb,h.left_bound,h.right_bound,h.base_left,h.base_right,h.gap⟩

namespace Gate

structure OpenSets (g : Gate) : Prop where
  base : ∀ k < g.count, IsOpen (g.base k)
  piece : ∀ i, ∀ k < g.count, IsOpen (g.piece i k)
  hole : IsOpen g.hole
  wing : ∀ i, IsOpen (g.wing i)
  keep : ∀ i, IsOpen (g.keep i)
  guard : ∀ i, IsOpen (g.guard i)
  cut : ∀ i, IsOpen (g.cut i)

theorem open_inner (g : Gate) : g.inner.OpenSets :=
  ⟨fun _ _ => isOpen_interior,fun _ _ _ => isOpen_interior,isOpen_interior,
    fun _ => isOpen_interior,fun _ => isOpen_interior,fun _ => isOpen_interior,
    fun _ => isOpen_interior⟩

end Gate
end UniqueCFT.Entropy.Sweep.Curve
