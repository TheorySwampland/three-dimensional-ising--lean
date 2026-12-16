module

public import UniqueCFT.Geometry.Pulse.SliceRegion
public import UniqueCFT.Geometry.Pulse.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single tilted chart for the entire first seam

The separation margin puts the unbounded seam uniformly inside the
opposite inward wedge. A plane tilted toward the second cut therefore
covers the entire first seam at once. This choice avoids a uniform
thickening estimate for projected disks near the ends of a finite box.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {r c a L : ℝ} {s : Rails a L}

def inwardChart (a : ℝ) : Point ≃ₜ Point := (secondRail a).trans firstRail

theorem inwardChart_apply (a : ℝ) (p : Point) :
    inwardChart a p = (-(p.1-a),p.2.1,-p.2.2) := rfl

theorem inwardChart_spacelike (a : ℝ) (p q : Point) :
    spacelike (inwardChart a p) (inwardChart a q) ↔ spacelike p q :=
  (reflect_spacelike _ _).trans (shiftRail_spacelike _ _ _)

def seamFrame (a : ℝ) (hr : 0 < r) (c : ℝ) : Point ≃ₜ Point :=
  (tilt hr c).trans (inwardChart a).symm

theorem seamFrame_apply (a : ℝ) (hr : 0 < r) (c : ℝ) (p : Point) :
    seamFrame a hr c p = (a-r*p.1,p.2.1,-(p.2.2/r+c)) := by
  change (-(r*p.1) - -a,p.2.1,-(p.2.2/r+c)) = _
  simp [sub_eq_add_neg,add_comm]

theorem seamFrame_spacelike (a : ℝ) (hr : 0 < r) (c : ℝ) (p q : Point) :
    spacelike (seamFrame a hr c p) (seamFrame a hr c q) ↔ spacelike p q := by
  rw [← inwardChart_spacelike a]
  simpa only [seamFrame,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
    using tilt_spacelike hr c p q

theorem seamFrame_first (a : ℝ) (hr : 0 < r) (c x u : ℝ) :
    (seamFrame a hr c).symm (0,x,u) = (a/r,x,r*(-u-c)) := by
  change ((-(0-a))/r,x,r*(-u-c)) = _
  simp

namespace Rails

def firstEdge (s : Rails a L) : Set Point := range (fun x => (0,x,s.g x))

theorem first_margin (s : Rails a L) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ inwardChart a '' s.firstEdge, d < p.1 ∧
      (p.1,p.2.1,p.2.2-d) ∈ region (-s.k) := by
  obtain ⟨δ,hd,he⟩ := s.gap
  let d := min a δ / 2
  have ht : 0 < min a δ := lt_min s.pos hd
  have h₁ : d < a := by unfold d; linarith only [ht,min_le_left a δ]
  have h₂ : d < δ := by unfold d; linarith only [ht,min_le_right a δ]
  refine ⟨d,half_pos ht,?_⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [inwardChart_apply]
  simp only [zero_sub, neg_neg]
  refine ⟨h₁, mem_region_of_spacelike s.k_cont.neg
    (L := L) (c := -a) (fun x hx => congrArg Neg.neg (s.k_out x hx)) s.pos ?_⟩
  intro y
  have h := mul_lt_mul_of_pos_left (h₂.trans_le (he x y)) s.pos
  rw [mul_add, mul_div_cancel₀ _ s.pos.ne'] at h
  simp only [spacelike, Pi.neg_apply, sub_zero]
  linarith only [h]

/-- A single plane whose open development includes both the changed
and the two unbounded flat parts of the first seam. -/
theorem Guarded.edge_frame (hs : s.Guarded) :
    ∃ (r : ℝ) (hr : 0 < r) (c : ℝ) (B : Set ℂ), IsOpen B ∧
      (seamFrame a hr c).symm '' s.firstEdge ⊆ develop B ∧
      seamFrame a hr c '' develop B ⊆ s.lowerInterior := by
  obtain ⟨d,hd,h⟩ := s.first_margin
  obtain ⟨C,hC⟩ := hs.lower
  have hl : Slope s.k C := fun x y => by rw [abs_sub_comm]; exact hC x y
  obtain ⟨M,hM⟩ := s.bounded_k
  obtain ⟨r,hr,he⟩ := exists_tilt_of_margin (g := -s.k) (c := -M) (M := M)
    s.k_cont.neg hl.neg (fun x => neg_le_neg (abs_le.mp (hM x)).2)
    (fun x => (show -s.k x ≤ M by linarith only [(abs_le.mp (hM x)).1])) hd h
  refine ⟨r,hr,-M,_,open_tiltWindow hr (-M) (-s.k),?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩ z hz
    apply he _ (mem_image_of_mem _ hp) z
    intro ht
    apply mem_shadow.mp hz
    change spacelike ((tilt hr (-M)).symm (inwardChart a p)) (plane z)
    rw [← tilt_spacelike hr (-M), Homeomorph.apply_symm_apply]
    exact ht
  · rintro _ ⟨p,hp,rfl⟩
    change inwardChart a ((inwardChart a).symm (tilt hr (-M) p)) ∈ region (-s.k)
    rw [Homeomorph.apply_symm_apply]
    exact tilt_inside hr (-M) _ (mem_image_of_mem _ hp)

end Rails
end UniqueCFT.Geometry.Pulse
end
