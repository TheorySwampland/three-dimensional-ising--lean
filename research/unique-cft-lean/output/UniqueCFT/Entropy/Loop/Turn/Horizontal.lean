module

public import UniqueCFT.Entropy.Loop.Turn.Jacobian
public import UniqueCFT.Entropy.Loop.Turn.VelocityLaw
public import UniqueCFT.Entropy.Loop.Turn.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual velocity of a shrinking rotated arm pays for its
incoming force. The pointwise comparison is only needed on the
finite horizontal window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set MeasureTheory

variable {R δ t : ℝ} {F : ℝ → ℝ} {g : ℂ → ℝ}

theorem Range.horizontal (h : Range R δ) (ht : t ∈ Icc 0 δ)
    (hF : IntegrableOn F (Ioi 0)) (hf : ∀ y, 0 < y → 0 ≤ F y)
    (hg : ∀ x ∈ Ioo 0 (64*R), 0 ≤ g (Complex.mk (-x) (-(roof R t x))))
    (hi : IntegrableOn (fun x => vel R t x * g (Complex.mk (-x) (-(roof R t x))))
      (Ioo 0 (64*R)))
    (he : ∀ y, 0 < y → (arm (radius R t) t (incline t) y).re < 64*R →
      F y ≤ g (-(arm (radius R t) t (incline t) y))) :
    R/2 * (∫ y in Ioc 0 (R/2), F y) ≤
      ∫ x in Ioo 0 (64*R), vel R t x * g (Complex.mk (-x) (-(roof R t x))) := by
  let s := radius R t
  let β := incline t
  let A := fun y => (arm s t β y).re
  have ha : AtAngle s t β := h.angle ht
  have hs : s ∈ Icc (R/2) R := h.scale t ht
  have hb : 1/8 ≤ β := (incline_range (h.times ht)).1
  have hw {y x : ℝ} (hy : 0 < y) (hx : A y = x) (hu : x < 64*R) :
      F y ≤ g (Complex.mk (-x) (-(roof R t x))) := by
    rw [← hx]
    have hm : (arm s t β y).im = roof R t (A y) := arm_im ha hy
    rw [← hm]
    exact he y hy (hx.trans_lt hu)
  refine horizontal_bound ha hb hs.2 hF hi
    (fun x hx => mul_nonneg (vel_pos h ht hx).le (hg x hx)) ?_ ?_
  · intro φ hφ
    have hu := hφ.2.trans_lt ha.beta.2
    have hp := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ⟨hφ.1.le,hu.le⟩ hφ.1
    rw [cos_zero] at hp
    have hy : 0 < rise s φ := mul_pos ha.1 (sub_pos.mpr hp)
    have hx := arm_rise ha (Ioc_subset_Icc_self hφ)
    have hm := ha.project_mono.monotoneOn (Ioc_subset_Icc_self hφ)
      (right_mem_Icc.mpr ha.beta.1.le) hφ.2
    have hk := hm.trans_lt (ha.join_upper.trans_lt (show s < 64*R by
      linarith only [hs.2,h.positive]))
    have hf' := hw hy hx hk
    have hs' := sin_pos_of_mem_Ioo (show φ ∈ Ioo 0 π from ⟨hφ.1,hu⟩)
    have hv := (mul_le_mul_of_nonneg_right hs.1 hs'.le).trans (vel_arc_lower h ht hφ)
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul hv hf' (hf _ hy) ((mul_nonneg (half_pos h.positive).le hs'.le).trans hv)
  intro y hy
  have hy' := (rise_nonneg ha.1.le β).trans_lt hy.1
  have hl := arm_join_le ha hy.1.le
  have hu := arm_upper ha hb hs.2 (Ioc_subset_Icc_self hy)
  have hk := hu.trans_lt (show 32*R < 64*R by linarith only [h.positive])
  have hv := vel_line_lower h ht hl hu
  exact mul_le_mul hv (hw hy' rfl hk) (hf y hy') (h.positive.le.trans hv)

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
