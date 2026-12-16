module

public import UniqueCFT.Lattice.Loop.ContactCorridorInset
import Mathlib.Tactic.Linarith

/-!
The open channels have the same closure as the removed material.
Each has rectifiable frontier. Their closures are separated inside
the conditioning window.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Real Metric Curve Narrow Reverse Bornology

variable (p : Board) {o : Bool}

theorem channel_bound (ho : p.active o) : IsBounded (p.channel o) :=
  isBounded_iff_forall_norm_le.mpr ⟨18,fun _ hz => p.bound_E (p.channel_hole ho hz).1⟩

theorem channel_cover (ho : p.active o) : CurveCover (frontier (p.channel o)) := by
  have h₁ : Wall {z | p.ρ^2 < side p.m z^2 + (p.D-p.ρ-height p.m o z)^2} := by
    apply (outerRim_cover p.m p.D p.ρ o).mono
    intro z hz
    have hx := (lines_side p.m).cont
    have hy := (lines_height p.m o).cont
    have he : p.ρ^2 = side p.m z^2 + (p.D-p.ρ-height p.m o z)^2 :=
      frontier_lt_subset_eq continuous_const
        ((hx.pow 2).add ((continuous_const.sub hy).pow 2)) hz.1
    rw [outerRim,mem_ofPred_eq,← sq_eq_sq₀ (norm_nonneg _) p.pos.le,outerFrame_sq,
      sub_sq_comm]
    exact he.symm
  have h₂ : Wall {z | side p.m z^2 + (p.L+12*p.ρ-height p.m o z)^2 < (10*p.ρ)^2} := by
    have he : {z | side p.m z^2 + (p.L+12*p.ρ-height p.m o z)^2 < (10*p.ρ)^2} =
        outerBase p.m (p.L+22*p.ρ) (10*p.ρ) o := by
      ext z
      rw [mem_ofPred_eq,mem_outerBase (by linarith only [p.pos]),
        show p.L+22*p.ρ-10*p.ρ = p.L+12*p.ρ by ring,sub_sq_comm]
    rw [he]
    exact (outerBase_cover _ _ _ _).mono inter_subset_left
  have hy := lines_height p.m o
  exact (((lines_side p.m).abs.lt (2*p.ρ)).inter ((hy.lt _).inter
    (h₁.inter ((hy.gt _).union h₂)))).cover
      fun _ hz => (p.bound_E (p.channel_hole ho hz).1).trans (by norm_num)

def channels := if p.both then p.channel false ∪ p.channel true else p.channel false

theorem channels_open : IsOpen p.channels := by
  rw [channels]
  split
  · exact (p.channel_open _).union (p.channel_open _)
  exact p.channel_open _

theorem channels_sub : p.channels ⊆ interior p.hole := by
  apply interior_maximal _ p.channels_open
  rw [channels]
  split
  · next h => exact union_subset (p.channel_hole (Or.inr rfl)) (p.channel_hole (Or.inl h))
  exact p.channel_hole (Or.inr rfl)

theorem hole_sub : p.hole ⊆ closure p.channels := by
  intro z hz
  obtain ⟨o,ho,he⟩ := p.rimmed_of_hole hz
  rw [p.rimmed_eq] at he
  apply closure_mono _ he
  rw [channels]
  split
  · cases o
    · exact subset_union_left
    exact subset_union_right
  next hn =>
    rw [ho.resolve_left hn]

theorem channels_eq : closure p.channels = closure (interior p.hole) :=
  Subset.antisymm (closure_mono p.channels_sub)
    (closure_minimal (interior_subset.trans p.hole_sub) isClosed_closure)

theorem channel_inside (ho : p.active o) : closure (p.channel o) ⊆ p.E :=
  (closure_mono (p.channel_hole ho)).trans p.hole_closure

end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
