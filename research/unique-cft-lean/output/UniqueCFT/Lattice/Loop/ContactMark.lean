module

public import UniqueCFT.Lattice.Loop.ContactValid
public import UniqueCFT.Lattice.Loop.ContactReverseBoundary
public import UniqueCFT.Lattice.Loop.ContactRegion
import Mathlib.Tactic.Linarith

/-!
Rectifiability of the excavation and the local components in the
first round. In addition to the original edges, only straight cuts
and arcs of the two auxiliary disks are used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric Curve Narrow Bornology Reverse

variable {m D ρ : ℝ}

theorem outerBase_cover (m D ρ : ℝ) (o : Bool) : CurveCover (frontier (outerBase m D ρ o)) := by
  apply (outerRim_cover m D ρ o).mono
  intro z hz
  have he : outerBase m D ρ o = {z | ‖outerFrame m D ρ o z‖ < ρ} := by
    ext
    rw [outerBase,mem_preimage,mem_ball,dist_zero_right]
    rfl
  rw [he] at hz
  have hc : Continuous (outerFrame m D ρ o) := (frame_isometry _ _).continuous
  exact frontier_lt_subset_eq hc.norm (continuous_const (y := ρ)) hz

theorem outerBase_bounded (m D ρ : ℝ) (o : Bool) : IsBounded (outerBase m D ρ o) :=
  (frame_window (rayFrame m o) (Complex.mk 0 (D-ρ)) (window_ball _ _)).bounded

theorem outerPiece_bounded (m D ρ : ℝ) (o i : Bool) : IsBounded (outerPiece m D ρ o i) := by
  rw [outerPiece]
  split <;> exact (frame_window _ _ (window_openWing _ _ _)).bounded

namespace Board

variable (p : Board)

theorem inner_wall (o : Bool) : Wall {z | p.innerBand o z} := by
  have he := circle_wall p.m p.L p.ρ o true (by
    simp only [radius,ite_true]
    linarith only [p.pos])
  simp only [radius,high,ite_true,sub_sq_comm (p.L+12*p.ρ)] at he
  exact (((lines_height p.m o).shift p.L).abs.lt (4*p.ρ)).inter he

theorem retained_wall : Wall {z | p.retained z} := by
  let F (o : Bool) := {z | p.D-3*p.ρ/2 < height p.m o z} ∪
    (outerBase p.m p.D p.ρ o ∪ {z | p.innerBand o z})
  have hf (o : Bool) : Wall (F o) := by
    have ht : Wall (outerBase p.m p.D p.ρ o) :=
      (outerBase_cover _ _ _ _).mono inter_subset_left
    exact ((lines_height p.m o).gt _).union (ht.union (p.inner_wall o))
  by_cases hn : p.both = true
  · have he : {z | p.retained z} = F false ∪ F true := by
      ext z
      simp only [retained,active,hn,F,Bool.exists_bool,mem_union,mem_ofPred_eq,true_or,true_and]
    rw [he]
    exact (hf _).union (hf _)
  have he : {z | p.retained z} = F false := by
    ext z
    simp [retained,active,hn,F]
  rw [he]
  exact hf _

theorem hole_cover (he : CurveCover (frontier p.E)) : CurveCover (frontier p.hole) := by
  have hh : Wall p.E := he.mono inter_subset_left
  have ht : Wall {z | p.retained z}ᶜ := by
    rw [Wall,frontier_compl]
    exact p.retained_wall
  exact (hh.inter (((lines_side _).abs.lt (2*p.ρ)).inter ht)).cover
    fun _ hz => (p.bound_E hz.1).trans (by norm_num)

theorem base_regions (k : ℕ) : CurveCover (frontier (p.base k)) ∧ IsBounded (p.base k) := by
  unfold base
  split
  · exact ⟨innerBase_cover ⟨p.lower,p.lower_le⟩ p.pos p.tiny _,
      innerBase_bounded ⟨p.lower,p.lower_le⟩ p.pos p.tiny _⟩
  exact ⟨outerBase_cover _ _ _ _,outerBase_bounded _ _ _ _⟩

theorem piece_bounded (i : Bool) (k : ℕ) : IsBounded (p.piece i k) := by
  unfold piece
  split
  · exact innerPiece_bounded ⟨p.lower,p.lower_le⟩ p.pos p.tiny _ _
  exact outerPiece_bounded _ _ _ _ _

end Board
end UniqueCFT.Entropy.Sweep.ArcLoop
end
