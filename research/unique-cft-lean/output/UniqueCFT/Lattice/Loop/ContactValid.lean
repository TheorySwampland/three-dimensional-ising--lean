module

public import UniqueCFT.Lattice.Loop.ContactGroup
public import UniqueCFT.Lattice.Loop.ContactRetain
import Mathlib.Tactic.Linarith

/-!
The first cut of the annular contact and of each mixed angular increment
satisfies the geometric hypotheses for the opening and guard estimates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Curve Metric

namespace Board

variable (p : Board) {z : ℂ}

theorem bound_E (hz : z ∈ p.E) : ‖z‖ ≤ 18 :=
  (p.track.band z hz).2.le.trans p.upper

theorem bound (hz : z ∈ p.rail.support) : ‖z‖ + 2*p.δ ≤ 20 := by
  have hh : ‖z‖ ≤ 18 := by
    rcases hz with (hz|hz)|hz
    · exact (p.first z hz).2
    · exact (p.second z hz).2
    exact p.bound_E hz.1
  linarith only [hh,p.tiny,p.thin]

theorem deep : p.rail.gate.separated p.hole (p.U ∪ p.E)ᶜ := by
  left
  intro z hz _
  refine ⟨(p.bound_E hz.1).trans (by norm_num : (18:ℝ) ≤ 20),?_⟩
  intro w hw _
  exact le_of_not_gt fun hd => hw (Or.inr (p.hole_inside hz hd))

theorem valid : p.rail.Valid := by
  refine ⟨fun _ hz => p.bound hz,fun z hz => ?_,fun z hz => ?_,
    p.left,p.right,fun _ hz => hz.1,p.deep,p.joint_subset,fun _ hz => p.joint_width hz,
    ?_,p.keep_ends,fun i => (p.cut_ends i).trans subset_union_left,p.distinct_ends,p.groups⟩
  · exact (mul_pos two_pos p.pos).trans_le (p.first z hz).1
  · exact (p.second z hz).1.trans_lt (neg_neg_of_pos (mul_pos two_pos p.pos))
  intro z hz he
  exact Or.inr (Or.inl (Or.inl ⟨he,(p.bound_E hz.1).trans (by norm_num)⟩))

theorem cuts : p.rail.gate.Cuts ∅ := p.valid.cuts
theorem opens : p.rail.gate.Opens ∅ p.E p.U p.V := p.valid.opens
theorem seam : Narrow.CurveCover p.rail.gate.seam := portSeam_cover _ _ _

end Board

variable {d r m ρ : ℝ} {A B U V : Set ℂ} {both : Bool}

theorem ContactRange.bounded_hit (h : ContactRange d r) {z : ℂ} {t : ℝ}
    (hz : dist z (orbit d t) ≤ r) : ‖z‖ ≤ 18 := by
  have hh := dist_triangle z (orbit d t) 0
  rw [dist_zero_right,dist_zero_right,orbit_norm h.large] at hh
  linarith only [hh,hz,h.bound,h.upper]

def trackBoard (h : ContactRange d r) (hf : Flanks d r m A B)
    (ht : Track d r m both (A ∩ B)) (hu : U ⊆ A \ B) (hv : V ⊆ B \ A)
    (h₁ : ∀ z ∈ closure (A \ B), 2*ρ ≤ side m z)
    (h₂ : ∀ z ∈ closure (B \ A), side m z ≤ -(2*ρ))
    (hp : 0 < ρ) (hs : 200*ρ ≤ lineWidth) : Board where
  d := d
  r := r
  m := m
  ρ := ρ
  both := both
  E := A ∩ B
  U := U
  V := V
  range := h
  track := ht
  pos := hp
  small := hs
  first z hz := by
    have hw := subset_closure (hu hz)
    obtain ⟨_,_,_,he⟩ := hf.first z hw
    exact ⟨h₁ z hw,h.bounded_hit he⟩
  second z hz := by
    have hw := subset_closure (hv hz)
    obtain ⟨_,_,_,he⟩ := hf.second z hw
    exact ⟨h₂ z hw,h.bounded_hit he⟩
  left := disjoint_left.mpr fun _ hz hw => (hu hz).2 hw.2
  right := disjoint_left.mpr fun _ hz hw => (hv hz).2 hw.1

end UniqueCFT.Entropy.Sweep.ArcLoop
end
