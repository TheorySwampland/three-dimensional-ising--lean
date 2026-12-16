module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalSpace
public import UniqueCFT.Lattice.Loop.Splice.Inward.TightBoundary
public import UniqueCFT.Lattice.Loop.ContactPortionOpen
import Mathlib.Tactic.Linarith

/-! A common simultaneous motion for all measured states of the
secondary aperture. The transverse strip contracts while the two
quantum ends on either side grow in their common frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve Curve.LineCut Geometry.Collar.Band

def start (p : Track) := p.ρ/2048
def stop (p : Track) := (1+1/128)*start p

theorem start_pos (p : Track) : 0 < start p := div_pos p.size (by norm_num)

theorem interval (p : Track) : start p < stop p := by
  unfold stop
  linarith only [start_pos p]

variable {p : Track} {q w k : ℝ} {z : ℂ} {s : State} {i : Bool}

theorem positive (hq : q ∈ levels (start p)) : 0 < q := (start_pos p).trans_le hq.1

theorem lower (hq : q ∈ levels (start p)) : p.ρ/4096 ≤ q :=
  (show p.ρ/4096 ≤ start p by unfold start; linarith only [p.size]).trans hq.1

theorem upper (hq : q ∈ levels (start p)) : q ≤ p.ρ/1024 := by
  have hh := hq.2
  unfold start at hh
  linarith only [hh,p.size]

def placed (p : Track) (q : ℝ) (hq : q ∈ levels (start p)) :=
  p.tight_vertical.line q (positive hq)

theorem thresholds (p : Track) {q : ℝ} (hq : q ∈ levels (start p)) :
    (placed p q hq).Bend (lowCut q) (highCut (start p) q) :=
  levels_bend (start_pos p) hq rfl

def sliding (p : Track) (q : ℝ) (hq : q ∈ levels (start p)) :=
  (placed p q hq).flex (thresholds p hq)

theorem advance (hq : q ∈ levels (start p)) (_hw : w ∈ levels (start p))
    (hk : 1 < k) (hb : k*(64*p.ρ+q) = 64*p.ρ+w)
    (hi : (s.part i).broad (lowCut q) (highCut (start p) q) (orient i z.re))
    (hz : 0 < orient i z.re) :
    (s.part i).strict (lowCut w) (highCut (start p) w) (orient i (dilation p k z).re) := by
  have hs := mul_lt_mul_of_pos_right hk p.size
  have ht : k*q < w := by linarith only [hs,hb]
  have hlt := (lt_mul_of_one_lt_left (positive hq) hk).trans ht
  have hv : 0 < highCut (start p) q := by
    unfold highCut
    linarith only [hq.2,start_pos p]
  have he : orient i (dilation p k z).re = k * orient i z.re := by
    rw [dilation_re]
    cases i <;> simp [orient]
  rw [he]
  refine hi.strict (mul_pos (zero_lt_one.trans hk) hz) ?_ ?_
  · intro ha
    apply (mul_le_mul_of_nonneg_left ha (zero_lt_one.trans hk).le).trans_lt
    unfold lowCut
    linarith only [ht]
  intro ha
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left ha (zero_lt_one.trans hk).le)
  have hn := lt_mul_of_one_lt_left hv hk
  unfold highCut at *
  linarith only [hn,hlt]

theorem axis_joint (hq : q ∈ levels (start p)) (hs : s.Fits)
    (hi : (s.part i).broad (lowCut q) (highCut (start p) q) 0) : s.joint = true := by
  rcases hs with hs|hs
  · exact hs
  rcases hs i with he|he
  · rw [he] at hi
    exact (show False from hi.2).elim
  rw [he] at hi
  have hu : highCut (start p) q ≤ 0 := hi.2
  unfold highCut at hu
  linarith only [hu,hq.2,start_pos p]

theorem grow (hq : q ∈ levels (start p)) (hw : w ∈ levels (start p)) (hqw : q < w)
    (hv : (sliding p w hw).Valid) (hr : (sliding p w hw).gate.Regions)
    (hs : s.Fits) (hz : z ∈ closure (s.area (sliding p q hq).gate.inner)) :
    dilation p (factor p q / factor p w) z ∈
      interior (closure (s.area (sliding p w hw).gate.inner)) := by
  have hk := factor_gt p (positive hq) hqw
  have hb := factor_balance p (positive hq) hqw
  let y := dilation p (factor p q / factor p w) z
  have hj (ht : s.joint = true) (hy : y ∈ joint p w) :
      y ∈ interior (closure (s.area (sliding p w hw).gate.inner)) := by
    apply State.interior_central (thresholds p hw) hr ht
    rw [placed,p.tight_vertical.joint_eq]
    exact interior_maximal subset_closure (isOpen_ball.union isOpen_ball) hy
  rcases State.closure_cases (thresholds p hq) hz with ⟨ht,h₁⟩|⟨i,h₁,h₂⟩
  · rw [placed,p.tight_vertical.joint_eq] at h₁
    exact hj ht (joint_moves hk hb h₁)
  have hy : y ∈ room p w := room_moves hk hb
    (closure_mono (fun _ hz => p.tight_vertical.support_room (positive hq) (lower hq) (upper hq) hz) h₁)
  have hd : y ∉ closure p.chamber := moves_away hk (support_outside p.tight_vertical (p.tight_sub false) (p.tight_sub true) (positive hq) h₁)
  change (s.part i).broad _ _ (orient i z.re) at h₂
  rcases h₂.1.eq_or_lt with he|he
  · rw [← he] at h₂
    have hr' : z.re = 0 := by cases i <;> simpa [orient] using he.symm
    have hx : y.re = 0 := by unfold y; rw [dilation_re,hr',mul_zero]
    exact hj (axis_joint hq hs h₂) (room_axis (positive hw) hx hy hd)
  exact State.interior_closure hs (thresholds p hw) hv hr
    (chamber_outside p.tight_vertical (positive hw) hy hd) (advance hq hw hk hb h₂ he)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
