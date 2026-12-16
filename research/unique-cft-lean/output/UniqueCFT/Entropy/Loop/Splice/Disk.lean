module

public import UniqueCFT.Entropy.Loop.Splice.Trap
public import UniqueCFT.Entropy.Loop.Anchor.Reading
import Mathlib.Tactic.Linarith

/-! The disk centered at the endpoint of the sweep is present in
both local models. The open disk opposite it is absent. These
statements are global and do not use the size of the short plates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set MeasureTheory Metric Real Shoulder Shoulder.Fillet Geometry ArcLoop

variable {g : Bend} {ρ r R N β ψ : ℝ} {z : ℂ}

theorem disk_left (hr : 0 < r) (hb : β ∈ Ioc 0 (1/2:ℝ)) (hz : dist z (pole r) < r) :
    z ∈ Shoulder.left r β := by
  have hy := (pole_below hz).2
  have h₁ : -z.re < √(-z.im*(2*r - -z.im)) := by
    refine (neg_le_abs _).trans_lt ((lt_sqrt (abs_nonneg _)).mpr ?_)
    rw [sq_abs]
    linarith only [pole_dist z r,(sq_lt_sq₀ dist_nonneg hr.le).mpr hz]
  refine ⟨hy.2,neg_lt.mp ?_⟩
  rw [abscissa,reach]
  split
  · exact h₁
  exact h₁.trans_le (circle_le_tangent (by linarith only [hy.1]) (tan_half_pos hb)
    (neg_pos.mpr hy.2).le)

theorem disk_avoid (hr : 0 < r) (hb : β ∈ Ioc 0 (1/2:ℝ)) (hz : dist (-z) (pole r) < r) :
    z ∉ Shoulder.right r β := by
  obtain ⟨ha,hb⟩ := disk_left hr hb hz
  rw [Complex.neg_im] at ha
  rw [Complex.neg_im,neg_neg,Complex.neg_re,neg_lt_neg_iff] at hb
  rintro (h|h)
  · exact (neg_neg_iff_pos.mp ha).not_gt h
  exact hb.not_gt h.2

theorem Opening.joint_trap (h : g.Opening β) (hd : g.Reserve ρ) (hr : r ∈ g.interval) :
    g.Trap ρ r (g.reference β r) := by
  refine ⟨h.reference hr,?_,?_⟩
  · intro z hz
    apply left_joint
    exact disk_left (g.positive hr) h.range (by rw [g.local_dist]; exact hd.center hr.1.le hz)
  intro z hz he
  have hh : dist (-g.localAt r z) (pole (g.T-r)) < g.T-r := by
    rw [g.second_dist]
    exact hd.center (g.opposite hr).1.le hz
  exact disk_avoid (g.positive (g.opposite hr)) h.range hh (joint_right _ _ _ _ he)

theorem Opening.cap_trap (h : g.Opening β) (hd : g.Reserve ρ) (hr : 0 < r)
    (he : g.T = N*R+N*r) (hi : N*r ∈ g.interval) (hψ : ψ ∈ Icc (π/4) (π/2)) :
    g.Trap ρ (N*r) (g.cap N R r ψ) := by
  refine ⟨h.cap hr he hi hψ,?_,?_⟩
  · intro z hz
    rw [Bend.cap,mem_preimage,radial_test hr]
    exact ⟨0,⟨le_rfl,(by linarith only [pi_pos,hψ.1])⟩,
      by rw [neg_zero,radial_zero,g.local_dist]; exact hd.center hi.1.le hz⟩
  intro z hz ha
  change g.localAt (N*r) z ∈ Repair.upperSide N R r ψ at ha
  obtain ⟨t,_,ht⟩ := (radial_test hr _ _ _ _).mp ha
  have hu : g.T-N*r = N*R := by rw [he,add_sub_cancel_right]
  have hh : ‖radialPoint (N*R) (g.localAt (N*r) z)‖ < N*R := by
    rw [radial_norm,← hu,g.second_dist]
    exact hd.center (g.opposite hi).1.le hz
  have hp := dist_triangle_right (orbit (N*R+N*r) (-t)) (0 : ℂ)
    (radialPoint (N*R) (g.localAt (N*r) z))
  rw [dist_zero_right,orbit_norm (he ▸ g.total),dist_comm _ (radialPoint _ _),dist_zero_left] at hp
  linarith only [ht,hp,hh]

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
