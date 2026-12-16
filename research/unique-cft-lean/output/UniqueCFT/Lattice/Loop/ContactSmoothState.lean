module

public import UniqueCFT.Lattice.Loop.ContactSmoothSupport
public import UniqueCFT.Lattice.Loop.ContactPortionOpen
import Mathlib.Tactic.Linarith

/-! For all measured states of the second cut, the near boundary
moves out and the far boundary moves in in the rescaled frame.
When the center is absent the remaining portions avoid the axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size

open Set Metric Curve LineCut Tight Narrow
open scoped Classical

variable {m L ρ r u v : ℝ} {o : Bool} {z : ℂ} {j : State}

def Range (ρ u : ℝ) := u ∈ Icc (ρ/400) (ρ/380)

variable (s : Size L ρ r)

include s in
theorem interval : ρ/400 < ρ/380 := by linarith only [s.pos]

include s in
theorem radius_size (hu : Range ρ u) : Size L ρ u :=
  ⟨s.range,s.pos,s.small,by linarith only [hu.1,s.pos],by linarith only [hu.2,s.pos]⟩

theorem bend (m : ℝ) (o : Bool) (hu : Range ρ u) :
    ((s.radius_size hu).smoothLine m o).Bend (5*u/4) (ρ/240) := by
  constructor
  · exact le_rfl
  · change 5*u/4+u/4 ≤ ρ/240
    linarith only [hu.2,s.pos]
  change ρ/240 ≤ 7*u/4
  linarith only [hu.1,s.pos]

def trial (m : ℝ) (o : Bool) (u : ℝ) (hu : Range ρ u) :=
  ((s.radius_size hu).smoothLine m o).flex (s.bend m o hu)

def family (m : ℝ) (o : Bool) (u : ℝ) : LineCut :=
  if h : Range ρ u then s.trial m o u h
  else s.trial m o (ρ/400) ⟨le_rfl,s.interval.le⟩

theorem family_eq (m : ℝ) (o : Bool) (hu : Range ρ u) :
    s.family m o u = s.trial m o u hu := dite_eq_left hu

theorem family_valid (m : ℝ) (o : Bool) (u : ℝ) (hu : Range ρ u) : (s.family m o u).Valid := by
  rw [s.family_eq m o hu]
  exact (s.radius_size hu).smooth_flex (s.bend m o hu)

theorem family_regions (m : ℝ) (o : Bool) (u : ℝ) (hu : Range ρ u) :
    (s.family m o u).gate.Regions := by
  rw [s.family_eq m o hu]
  exact (s.radius_size hu).smooth_flex_regions (s.bend m o hu)

include s in
theorem family_factor (u : ℝ) (hu : Range ρ u) : 0 < factor ρ u :=
  inv_pos.mpr (by linarith only [s.pos,hu.1])

theorem trial_motion (hs : j.Fits) (hu : Range ρ u) (hv : Range ρ v) (hlt : u < v)
    (hz : z ∈ closure (j.area (s.trial m o u hu).gate.inner)) :
    move m L ρ o (factor ρ u / factor ρ v) z ∈
      interior (closure (j.area (s.trial m o v hv).gate.inner)) := by
  let c := s.radius_size hu
  let d := s.radius_size hv
  let k := factor ρ u / factor ρ v
  have h : Grow ρ u v k := Grow.ratio s.pos c.rad hlt
  have hr := d.smooth_flex_regions (s.bend m o hv)
  have hc (hj : j.joint = true) (hj' : z ∈ closure (joint m L ρ u o)) :
      move m L ρ o k z ∈ interior (closure (j.area (s.trial m o v hv).gate.inner)) := by
    apply State.interior_central (s.bend m o hv) hr hj
    change move m L ρ o k z ∈ interior (closure (d.line m o).joint)
    rw [d.joint_eq]
    exact ((base_open _ _ _ _ _ _).union (base_open _ _ _ _ _ _)).subset_interior_iff.mpr
      subset_closure (h.joint_inside c.rad hj')
  rcases State.closure_cases (s.bend m o hu) hz with ⟨hj,hz⟩ | ⟨i,hz,hx⟩
  · exact hc hj (by rw [← c.joint_eq]; exact hz)
  let x := orient i (side m z)
  change (j.part i).broad (5*u/4) (ρ/240) x at hx
  rcases hx.1.eq_or_lt with hh|hp
  · have hj : j.joint = true := by
      rcases hs with hh'|hh'
      · exact hh'
      rcases hh' i with he|he
      · rw [he] at hx
        exact (show False from hx.2).elim
      rw [he] at hx
      have hi : ρ/240 ≤ x := hx.2
      linarith only [hi,hh,s.pos]
    have he : side m z = 0 := by
      rw [← abs_eq_zero,← abs_orient i,show orient i (side m z) = 0 from hh.symm,abs_zero]
    exact hc hj (c.axis_joint hz he)
  apply State.interior_closure hs (s.bend m o hv) (d.smooth_flex (s.bend m o hv)) hr
    (c.moved_support d h hz) (i := i)
  change (j.part i).strict (5*v/4) (ρ/240) (orient i (side m (move m L ρ o k z)))
  rw [move_side,sign_mul]
  refine hx.strict (mul_pos h.pos hp) (fun h₁ => ?_) (fun h₁ => ?_)
  · linarith only [mul_le_mul_of_nonneg_left h₁ h.pos.le,h.radius_lt]
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left (by linarith only [s.pos]) h.expands)
    (mul_le_mul_of_nonneg_left h₁ h.pos.le)

theorem family_motion (m : ℝ) (o : Bool) (j : State) (hs : j.Fits)
    (u : ℝ) (hu : Range ρ u) (v : ℝ) (hv : Range ρ v) (hlt : u < v)
    (z : ℂ) (hz : z ∈ closure (j.area (s.family m o u).gate.inner)) :
    (factor ρ u / factor ρ v) • (z-middle m L ρ o)+middle m L ρ o ∈
      interior (closure (j.area (s.family m o v).gate.inner)) := by
  rw [s.family_eq m o hu] at hz
  rw [s.family_eq m o hv]
  exact s.trial_motion hs hu hv hlt hz

end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size
end
