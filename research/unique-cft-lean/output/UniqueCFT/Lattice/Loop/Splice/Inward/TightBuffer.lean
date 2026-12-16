module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Tight
public import UniqueCFT.Lattice.Loop.Splice.Inward.Retain
import Mathlib.Tactic.Linarith

/-! The tightened contacts keep the original selected wings and
all allowed transverse buffers. At a buffered point, the radial
defect costs at most four times the radius times the buffer size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Metric Set Curve

variable (p : Track) {z w : ℂ} {i : Bool}

theorem wing_radius (hz : z ∈ p.plan.wing i) (j : Bool) :
    Vertical.radius p j < dist z (Vertical.focus p j) := by
  cases j
  · change p.capRadius < dist z (-pole p.capRadius)
    rcases hz.1 with (ha|ha)|ha
    · exact (p.pocket_arcs (Or.inl ha.1)).2
    · exact (p.pocket_arcs (Or.inr ha.1)).2
    rcases ha.1 with he|he
    · have hy := (pole_below (r := p.r) (z := z) he).2.2
      rw [← sq_lt_sq₀ p.cap_pos.le dist_nonneg,← sub_pos,upper_sq]
      linarith only [mul_neg_of_pos_of_neg p.cap_pos hy,sq_nonneg z.re,sq_nonneg z.im]
    exact (p.pocket_arcs he.1).2
  exact p.above_hole hz.1 hz.2.1

theorem retained_tight (hz : z ∈ p.plan.wing i) (hu : p.plan.coord i z ≤ 7*p.ρ/4)
    (hh : p.inward z) : z ∈ p.tight i := by
  refine ⟨p.inside_flank hz hh hu,fun j => ?_⟩
  exact ((sq_lt_sq₀ (Vertical.radius_pos p j).le dist_nonneg).mpr
    (p.wing_radius hz j)).trans_le (le_add_of_nonneg_right (mul_nonneg p.size.le (le_max_left _ _)))

theorem buffer_tight (hw : w ∈ p.plan.wing i)
    (hl : 5*p.ρ/4 ≤ p.plan.coord i w) (hu : p.plan.coord i w ≤ 7*p.ρ/4)
    (hd : dist z w < 2*p.δ) (hh : p.inward w) : z ∈ p.tight i := by
  refine ⟨p.buffer_flank hw hl hu hd hh,fun j => ?_⟩
  have hx : |w.re| = p.plan.coord i w := by
    rw [← hh.1]
    exact (abs_orient i _).symm.trans (abs_of_pos hw.2.2)
  have hv := (abs_sub_abs_le_abs_sub w.re z.re).trans (Vertical.re_lip _ _)
  rw [dist_comm] at hv
  have ht : p.ρ/2 ≤ max 0 (|z.re|-p.ρ/2) :=
    le_trans (by linarith only [hx,hv,hd,hl,p.thin,p.gap]) (le_max_right _ _)
  have hr : Vertical.radius p j ≤ p.r := by
    cases j
    · change p.r/(curvature-1) ≤ p.r
      exact div_le_self p.rad.le (by unfold curvature; norm_num)
    exact sub_le_self _ p.size.le
  have he := dist_triangle w z (Vertical.focus p j)
  rw [dist_comm w z] at he
  have hb : Vertical.radius p j - dist z (Vertical.focus p j) < 2*p.δ := by
    linarith only [he,hd,p.wing_radius hw j]
  linarith only [mul_lt_mul_of_pos_left hb (Vertical.radius_pos p j),
    mul_le_mul_of_nonneg_right hr p.gap.le,p.margin,mul_le_mul_of_nonneg_left ht p.size.le,
    sq_nonneg (Vertical.radius p j-dist z (Vertical.focus p j)),sq_pos_of_pos p.size]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
