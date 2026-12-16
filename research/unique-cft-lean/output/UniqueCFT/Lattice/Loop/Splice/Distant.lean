module

public import UniqueCFT.Lattice.Loop.Splice.Wall
import Mathlib.Tactic.Linarith

/-! Away from the two stations we can enlarge the actual wings
inside open sets with twice the angular and curvature constants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart

def remote (g : Bend) (r b L : ℝ) (i : Bool) :=
  closure ((if i then tail g r b L else head g r b) ∩ {z | g.d/64 ≤ |line r z|})

def room (g : Bend) (r b L : ℝ) (i : Bool) :=
  {z : ℂ | g.d/128 < orient i (line r z) ∧ ‖z‖ < 2*L ∧
    height r z < (2*curvature)*gap r z ∧
    if i then 2*(2*b*(2*r*z.re)) < gap r z else 2*gap r z < 2*b*(2*r*z.re)}

theorem room_open (g : Bend) (r b L : ℝ) (i : Bool) :
    IsOpen (room g r b L i) := by
  have hl : Continuous (fun z => orient i (line r z)) := by
    cases i <;> simp only [orient,line,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hh : Continuous (height r) := by unfold height; fun_prop
  have hg : Continuous (gap r) := by unfold gap; fun_prop
  change IsOpen ({z : ℂ | g.d/128 < orient i (line r z)} ∩ ({z : ℂ | ‖z‖ < 2*L} ∩
    ({z : ℂ | height r z < (2*curvature)*gap r z} ∩ {z : ℂ | if i then
      2*(2*b*(2*r*z.re)) < gap r z else 2*gap r z < 2*b*(2*r*z.re)})))
  apply (isOpen_lt continuous_const hl).inter
  apply (isOpen_lt continuous_norm continuous_const).inter
  apply (isOpen_lt hh (continuous_const.mul hg)).inter
  cases i
  · exact isOpen_lt (continuous_const.mul hg) (by fun_prop)
  exact isOpen_lt (by fun_prop) hg

theorem remote_compact (g : Bend) (r b L : ℝ) (i : Bool) :
    IsCompact (remote g r b L i) := by
  apply Bornology.IsBounded.isCompact_closure
  refine Bornology.IsBounded.subset ?_ inter_subset_left
  cases i
  · exact (forward_bounded _ _).subset inter_subset_left
  exact (backward_bounded _ _ _).subset inter_subset_left

end UniqueCFT.Entropy.Sweep.Splice
end
