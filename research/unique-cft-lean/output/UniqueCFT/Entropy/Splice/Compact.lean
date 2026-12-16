module

public import UniqueCFT.Entropy.Splice.Cover
import Mathlib.Tactic.Linarith

/-! The actual arcs leave a quadratic margin below their common
tangent. Retaining this margin permits a transverse cut of positive
width. Coordinates of the open wings are centered at the disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Geometry.Collar.Chart

def cap (r T : ℝ) := {z : ℂ | dist (z + pole r) (pole T) < T}

def approach (g : Bend) (r : ℝ) :=
  {z : ℂ | z.im < r ∧ (g.d/4 < z.re ∨ z ∈ cap r g.T)}

def retreat (g : Bend) (r : ℝ) :=
  {z : ℂ | z.re < -g.d/8 ∨ (z.re < 0 ∧ z ∈ cap r g.T) ∨ z.im < -r/4 ∨ 4*r < ‖z‖}

def head (g : Bend) (r b : ℝ) := forward r b ∩ approach g r
def tail (g : Bend) (r b L : ℝ) := backward r b L ∩ retreat g r

def ahead (g : Bend) (r b : ℝ) := {z : ℂ | z - pole r ∈ head g r b}
def behind (g : Bend) (r b : ℝ) := {z ∈ wake r b | z - pole r ∈ retreat g r}

variable {g : Bend} {r b L : ℝ} {z : ℂ}

theorem cap_open (r T : ℝ) : IsOpen (cap r T) :=
  isOpen_ball.preimage (continuous_id.add continuous_const)

theorem head_open (g : Bend) (r b : ℝ) : IsOpen (head g r b) :=
  (forward_open _ _).inter ((isOpen_lt Complex.continuous_im continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_re).union (cap_open _ _)))

theorem retreat_open (g : Bend) (r : ℝ) : IsOpen (retreat g r) :=
  (isOpen_lt Complex.continuous_re continuous_const).union
    (((isOpen_lt Complex.continuous_re continuous_const).inter (cap_open _ _)).union
      ((isOpen_lt Complex.continuous_im continuous_const).union
        (isOpen_lt continuous_const continuous_norm)))

theorem tail_open (g : Bend) (r b L : ℝ) : IsOpen (tail g r b L) :=
  (backward_open _ _ _).inter (retreat_open _ _)

theorem behind_open (g : Bend) (r b : ℝ) : IsOpen (behind g r b) :=
  (wake_open _ _).inter ((retreat_open _ _).preimage (continuous_id.sub continuous_const))

theorem compact_windows (g : Bend) (hr : 0 < r) (b L : ℝ) :
    Curve.Windows (ball 0 r) (tail g r b L) (head g r b) := by
  have h := windows hr b L
  exact ⟨h.base,tail_open _ _ _ _,head_open _ _ _,h.base_bound,
    h.left_bound.subset inter_subset_left,h.right_bound.subset inter_subset_left,
    h.base_left.mono_right inter_subset_left,h.base_right.mono_right inter_subset_left,
    h.gap.mono inter_subset_left inter_subset_left⟩

theorem translated_cap : z - pole r ∈ cap r g.T ↔ dist z (pole g.T) < g.T := by
  simp only [cap,mem_ofPred_eq,sub_add_cancel]

namespace Guard

variable (h : Guard g r b)
include h

theorem active_tight : g.active ⊆ ahead g r b ∪ sphere (pole r) r := by
  intro z hz
  refine (h.active hz).imp (fun hh => ⟨hh,?_,?_⟩) id
  · simp only [Complex.sub_im,pole]
    linarith only [hz.1.2.2]
  simp only [Complex.sub_re,show (pole r).re = 0 from rfl,sub_zero]
  apply or_iff_not_imp_left.mpr
  intro hk
  have hx : z.re ≤ g.d := by linarith only [le_of_not_gt hk,g.radius]
  have hp := g.pivot_small hz.1.1.1 hx (g.active_box hz).2.2.1.le
  rw [translated_cap,← radiusAt_lt hz.1.2.2 g.total]
  exact (g.left hz.1 (hp.trans (by linarith only [g.total] : g.T/8 ≤ g.T))).1.mp
    (hz.2.2.trans_lt (by linarith only [g.total]))

private theorem positive_plate (hz : z ∈ g.plate) (hx : 0 < z.re) (ht : r < dist z (pole r)) :
    z ∈ ahead g r b := by
  refine ⟨h.front_box hz.1 hx ht,?_,?_⟩
  · simp only [Complex.sub_im,pole]
    linarith only [hz.1.2.2.2]
  simp only [Complex.sub_re,show (pole r).re = 0 from rfl,sub_zero]
  apply or_iff_not_imp_left.mpr
  intro hk
  have hp := g.pivot_small hx (by linarith only [le_of_not_gt hk,g.radius]) hz.1.2.2.1.le
  have ha : g.T/2 ∈ g.interval :=
    ⟨by linarith only [g.total],by linarith only [g.total]⟩
  rw [translated_cap]
  exact pole_mono (g.positive ha) ((g.front_left (hp.trans ha.1.le)).mp (g.plate_front ha hz))
    (half_le_self g.total.le)

theorem plate_tight : g.filled r ⊆
    ahead g r b ∪ behind g r b ∪ ball (pole r) r ∪ sphere (pole r) r := by
  rintro z (hz|hz)
  · rcases lt_trichotomy (dist z (pole r)) r with ht|ht|ht
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ht
    apply Or.inl
    apply Or.inl
    rcases lt_or_ge 0 z.re with hx|hx
    · exact Or.inl (h.positive_plate hz hx ht)
    have hx' : z.re < 0 := hx.lt_of_ne fun he => by
      have hu := (above h.reserve.pos ht)
      rw [shifted_height,he] at hu
      linarith only [hu,mul_neg_of_pos_of_neg
        (show 0 < z.im+2*r by linarith only [hz.1.2.2.1,h.thickness,g.radius]) hz.1.2.2.2]
    refine Or.inr ⟨h.back_box hz.1 hx ht,Or.inr (Or.inl ⟨?_,translated_cap.mpr ?_⟩)⟩
    · simpa only [Complex.sub_re,pole,sub_zero] using hx'
    exact pole_mono (by linarith only [g.total]) (g.plate_left hz hx)
      (by linarith only [g.total])
  exact Or.inl (Or.inr hz)

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
