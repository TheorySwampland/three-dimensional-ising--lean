module

public import UniqueCFT.Lattice.Loop.Splice.Inward.RiseNear
public import UniqueCFT.Lattice.Loop.Splice.Inward.RisePad
public import UniqueCFT.Lattice.Loop.Splice.Inward.RiseStrip
public import UniqueCFT.Lattice.Loop.Splice.Inward.Level
import Mathlib.Tactic.Linarith

/-! If the growth moves a point across its signed axis, the source
state must include the central region. The image is then captured
by one of the two enlarged central regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor Curve LineCut
open Geometry.Collar.Band (levels lowCut highCut)

variable (p : Track)

theorem joint_open : IsOpen p.plan.joint := by
  rw [p.joint_eq]
  have hf : Continuous p.localFrame := (Curve.frame_isometry _ _).continuous
  refine IsOpen.union ?_ (isOpen_ball.preimage hf)
  exact (placed p.rad p.b p.s p.d p.L).base.inter
    ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
      ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
        (isOpen_lt continuous_const (continuous_id.dist continuous_const))))

namespace Rise

variable {p : Track} {a x y k : ℝ} {z : ℂ} {s : State} {i : Bool} (h : Rise p x y k)
include h

theorem wing_floor (hz : z ∈ closure (h.start.plan.wing i)) :
    p.r-x ≤ dist z (pole p.r) :=
  closure_minimal (s := h.start.plan.wing i) (fun _ hz => (h.start.above_hole hz.1 hz.2.1).le)
    (isClosed_le continuous_const (continuous_id.dist continuous_const)) hz

theorem cross (ha : 0 < a) (hx : x ∈ levels a) (hy : y ∈ levels a) (hs : s.Fits)
    (hz : z ∈ closure (h.start.plan.wing i))
    (hb : (s.part i).broad (lowCut x) (highCut a x) (orient i (p.axisCut z)))
    (hn : orient i (p.axisCut (lift p.r p.b k z)) ≤ 0) :
    s.joint = true ∧ lift p.r p.b k z ∈ h.finish.plan.joint := by
  have hm : |orient i (p.axisCut (lift p.r p.b k z)) - k*orient i (p.axisCut z)| ≤
      2*(k-1)*(p.b*p.r) := by
    cases i
    · exact p.level_shift h.step z
    change |-_ - k*(-_)| ≤ _
    rw [mul_neg,neg_sub_neg,abs_sub_comm]
    exact p.level_shift h.step z
  have hu : orient i (p.axisCut z) ≤ 2*(k-1)*(p.b*p.r) := by
    linarith only [(abs_le.mp hm).1,hn,le_mul_of_one_le_left hb.1 h.step.le]
  have hw : 2*(k-1)*(p.b*p.r) < x := by
    linarith only [hx.1,hy.2,ha,h.wide,mul_pos (zero_lt_one.trans h.step) h.pos]
  constructor
  · rcases hs with he|he
    · exact he
    rcases he i with he|he
    · rw [he] at hb
      exact (show False from hb.2).elim
    rw [he] at hb
    have hh : highCut a x ≤ orient i (p.axisCut z) := hb.2
    unfold highCut at hh
    linarith only [ha,hx.2,hu,hw,hh]
  have hl : |p.axisCut z| ≤ 2*(k-1)*(p.b*p.r) := by
    rw [← abs_orient i,abs_of_nonneg hb.1]
    exact hu
  have ht : |p.axisCut z| < 2*x := by linarith only [hl,hw,h.pos]
  rw [h.finish.joint_eq]
  rcases h.start.strip_closure hz ht with ⟨he,hv,hc⟩|⟨he,hv⟩
  · change p.axisCut z = z.re at he
    rw [he] at hl
    exact Or.inl (h.near_cross (h.wing_floor hz) hl hv hc)
  change p.axisCut z = p.across z at he
  rw [he] at hl
  exact Or.inr (h.pad_cross hl hv)

end Rise
end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
