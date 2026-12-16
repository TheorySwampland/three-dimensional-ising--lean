module

public import UniqueCFT.Entropy.Loop.Anchor.Joint
public import UniqueCFT.Entropy.Repair.Contact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The measured part of the active arc. Its clock recovers the
physical radius. The excess over simultaneous motion has a strictly
positive lower bound on a fixed angular band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Shoulder Shoulder.Fillet

variable (g : Bend) {β r φ : ℝ}

def tip (r φ : ℝ) : ℂ := ⟨r*sin (g.α-φ),r*(cos (g.α-φ)-1)⟩

def speed (φ : ℝ) := 1 - cos (g.α-φ)

theorem tip_local (r φ : ℝ) :
    g.localAt r (g.tip r φ) = ⟨-(r*sin φ),r*(cos φ-1)⟩ := by
  apply Complex.ext <;> simp only [local_re,local_im,tip,sin_sub,cos_sub]
  · linear_combination -(r*sin φ) * sin_sq_add_cos_sq g.α
  linear_combination (r*cos φ) * sin_sq_add_cos_sq g.α

theorem continuous_tip : Continuous (fun p : ℝ × ℝ => g.tip p.1 p.2) := by
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_fst.mul (continuous_sin.comp (continuous_const.sub continuous_snd))).prodMk
      (continuous_fst.mul ((continuous_cos.comp (continuous_const.sub continuous_snd)).sub
        continuous_const)))

variable {g}

theorem Opening.relative (h : g.Opening β) (hφ : φ ∈ Ioo 0 (β/2)) :
    g.α-φ ∈ Ioo (β/4) g.α :=
  ⟨by linarith only [hφ.2,h.angle],sub_lt_self _ hφ.1⟩

theorem Opening.angles (h : g.Opening β) (hφ : φ ∈ Ioo 0 (β/2)) :
    0 < g.α-φ ∧ g.α-φ < g.α ∧ g.α < π/2 := by
  have he := h.relative hφ
  exact ⟨by linarith only [h.positive,he.1],he.2,
    by linarith only [h.angle,h.small,Real.pi_gt_three]⟩

theorem Opening.speed_lower (h : g.Opening β) (hφ : φ ∈ Ioo 0 (β/2)) :
    1-cos (β/4) ≤ g.speed φ :=
  sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (by linarith only [h.positive])
    (by linarith only [(h.angles hφ).2.1,(h.angles hφ).2.2,pi_pos]) (h.relative hφ).1.le) _

theorem Opening.tip_local (h : g.Opening β) (hr : 0 < r) (hφ : φ ∈ Ioo 0 (β/2)) :
    g.localAt r (g.tip r φ) = -point r β (Shoulder.rise r φ) := by
  rw [Bend.tip_local,point_rise hr.le (axis_angle_pi h.range)
    ⟨hφ.1.le, hφ.2.le.trans (half_le_self h.positive.le)⟩]
  apply Complex.ext <;> simp only [Geometry.asComplex,Complex.neg_re,Complex.neg_im,Shoulder.rise]
  ring

theorem Opening.tip_core (h : g.Opening β) (hr : r ∈ g.interval) (hφ : φ ∈ Ioo 0 (β/2)) :
    g.tip r φ ∈ g.core := by
  obtain ⟨hp,hl,hu⟩ := h.angles hφ
  have hb : g.α < π := hu.trans (half_lt_self pi_pos)
  have hs := sin_pos_of_pos_of_lt_pi hp (hl.trans hb)
  have hs' := strictMonoOn_sin (show g.α-φ ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hp,pi_pos],hl.le.trans hu.le⟩)
    ⟨by linarith only [hp,hl,pi_pos],hu.le⟩ hl
  have hc := strictAntiOn_cos ⟨hp.le,(hl.trans hb).le⟩ ⟨hp.le.trans hl.le,hb.le⟩ hl
  have hc' := strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨hp.le,(hl.trans hb).le⟩ hp
  rw [cos_zero] at hc'
  have he : r ≤ g.T := by linarith only [hr.2,g.total]
  refine ⟨⟨mul_pos (g.positive hr) hs,?_⟩,⟨?_,mul_neg_of_pos_of_neg (g.positive hr)
    (sub_neg.mpr hc')⟩⟩
  · rw [g.span]
    exact (mul_lt_mul_of_pos_left hs' (g.positive hr)).trans_le
      (mul_le_mul_of_nonneg_right he g.sine.le)
  change -g.Y < r*(cos (g.α-φ)-1)
  linarith only [mul_lt_mul_of_pos_left hc (g.positive hr),g.rise,
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (cos_le_one g.α))]

theorem Opening.tip_clock (h : g.Opening β) (hr : r ∈ g.interval) (hφ : φ ∈ Ioo 0 (β/2)) :
    g.clock (g.tip r φ) = r := by
  have hx := h.tip_core hr hφ
  have hp : g.pivot (g.tip r φ) ≤ r := by
    have he := g.local_pivot r (g.tip r φ)
    rw [Bend.tip_local] at he
    have hv : -(r*sin φ) = (g.pivot (g.tip r φ)-r)*sin g.α := he
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (hv.symm.trans_le
      (neg_nonpos.mpr (mul_nonneg (g.positive hr).le
        (sin_nonneg_of_nonneg_of_le_pi hφ.1.le
          (by linarith only [hφ.2,h.small,Real.pi_gt_three]))))) g.sine)
  rw [(g.left hx hp).2,radiusAt_eq hx.2.2 (g.positive hr),← g.local_dist,h.tip_local (g.positive hr) hφ]
  exact Shoulder.point_disk (g.positive hr) (axis_angle_pi h.range)
    ⟨hφ.1.le,hφ.2.le.trans (half_le_self h.positive.le)⟩

theorem Opening.tip_active (h : g.Opening β) (hr : r ∈ g.interval) (hφ : φ ∈ Ioo 0 (β/2)) :
    g.tip r φ ∈ g.active :=
  ⟨h.tip_core hr hφ,by rw [h.tip_clock hr hφ]; exact Ioo_subset_Icc_self hr⟩

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
