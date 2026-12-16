module

public import UniqueCFT.Lattice.Curve.SeparatorRadius
public import UniqueCFT.Lattice.Loop.ContactGate
public import UniqueCFT.Lattice.Curve.ArmCover
import Mathlib.Tactic.Linarith

/-! The open disk and the two terminal pieces are placed separately
at each crossing. Only their bounding circles need to be discarded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable (S : Separator P B U V) (r : ℝ)

def centerShift (i : Fin S.count) := rotation (S.θ i) (S.p i) - (r:ℂ)*Complex.I
def stone (i : Fin S.count) := {z | ‖S.q i z + (r:ℂ)*Complex.I‖ < r}
def pad (b : Bool) (i : Fin S.count) := {z | 0 < orient b (S.x i z) ∧ |S.x i z| < 2*r ∧
  -2*r < (S.q i z).im ∧ (S.q i z).im < 0 ∧ r < ‖S.q i z + (r:ℂ)*Complex.I‖}
def block (i : Fin S.count) := S.pad r false i ∪ S.stone r i ∪ S.pad r true i
def allStones := ⋃ i : Fin S.count, S.stone r i
def allPads (b : Bool) := ⋃ i : Fin S.count, S.pad r b i
def edge := S.seam ∪ ⋃ i : Fin S.count, frontier (S.stone r i)

theorem frame_eq (i : Fin S.count) (z : ℂ) :
    frame (S.θ i) (S.centerShift r i) z = S.q i z + (r:ℂ)*Complex.I := by
  rw [frame,centerShift,q,map_sub,sub_sub_eq_add_sub,add_sub_right_comm]

theorem stone_frame (i : Fin S.count) :
    S.stone r i = frame (S.θ i) (S.centerShift r i) ⁻¹' ball 0 r := by
  ext z
  rw [mem_preimage,mem_ball,dist_zero_right,S.frame_eq]
  rfl

theorem edge_cover : Narrow.CurveCover (S.edge r) := by
  apply S.cover.union
  have hh := Narrow.CurveCover.biUnion Finset.univ
    (f := fun i => frontier (S.stone r i)) (fun i _ => by
      rw [S.stone_frame]
      exact cover_frame _ _ ((Narrow.CurveCover.sphere _ _).mono frontier_ball_subset_sphere))
  simpa only [Finset.mem_univ,iUnion_true] using hh

theorem stone_open (i : Fin S.count) : IsOpen (S.stone r i) :=
  isOpen_lt (((S.continuous_q i).add continuous_const).norm) continuous_const

theorem pad_open (b : Bool) (i : Fin S.count) : IsOpen (S.pad r b i) := by
  have hx : Continuous (fun z => orient b (S.x i z)) := by
    cases b
    · exact S.continuous_x i
    exact (S.continuous_x i).neg
  have hy := Complex.continuous_im.comp (S.continuous_q i)
  exact (isOpen_lt continuous_const hx).inter ((isOpen_lt (S.continuous_x i).abs
    continuous_const).inter ((isOpen_lt continuous_const hy).inter
      ((isOpen_lt hy continuous_const).inter (isOpen_lt continuous_const
        ((S.continuous_q i).add continuous_const).norm))))

theorem pads_open (b : Bool) : IsOpen (S.allPads r b) :=
  isOpen_iUnion (S.pad_open r b)

theorem stones_open : IsOpen (S.allStones r) :=
  isOpen_iUnion (S.stone_open r)

end UniqueCFT.Entropy.Sweep.Curve.Separator
end
