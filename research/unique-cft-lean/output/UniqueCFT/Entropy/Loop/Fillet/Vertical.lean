module

public import UniqueCFT.Entropy.Loop.Fillet.Parallel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise formulas for both velocities, including the junctions.
Their bounds require no lower bound on the opening angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real

variable {s u β x θ : ℝ}

theorem angle_small (hb : β ∈ Icc (0:ℝ) (1/2)) : β ≤ π/2 := by
  linarith only [hb.2,two_le_pi]

theorem cos_lower (hb : β ∈ Icc (0:ℝ) (1/2)) : 1/2 ≤ cos β := by
  linarith only [one_sub_sq_div_two_le_cos (x := β),pow_le_pow_left₀ hb.1 hb.2 2]

theorem angle_sin (hb : β ∈ Icc (0:ℝ) (1/2)) : 0 ≤ sin β :=
  sin_nonneg_of_nonneg_of_le_pi hb.1 ((angle_small hb).trans (half_le_self pi_pos.le))

theorem phase_mem (hb : β ∈ Icc 0 (1/2)) (s u x : ℝ) : phase s u β x ∈ Icc 0 β := by
  unfold phase
  refine ⟨arcsin_nonneg.mpr (le_max_left _ _),?_⟩
  exact (monotone_arcsin (max_le (angle_sin hb) (min_le_right _ _))).trans_eq
    (arcsin_sin ((neg_nonpos.mpr pi_div_two_pos.le).trans hb.1) (angle_small hb))

theorem phase_left (hs : 0 < s) (hx : x ≤ -((s+u)*sin β)) :
    phase s u β x = 0 := by
  have hh : coord s u β x ≤ 0 := by unfold coord; linarith only [hx]
  rw [phase, max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg hh hs.le)),
    arcsin_zero]

theorem phase_right (hs : 0 < s) (hb : β ∈ Icc 0 (1/2)) (hx : -(u*sin β) ≤ x) :
    phase s u β x = β := by
  have hh : sin β ≤ coord s u β x/s := by
    rw [le_div_iff₀ hs,coord]
    linarith only [hx]
  rw [phase,min_eq_right hh,max_eq_right (angle_sin hb)]
  exact arcsin_sin ((neg_nonpos.mpr pi_div_two_pos.le).trans hb.1) (angle_small hb)

theorem phase_on_arc (hs : 0 < s) (hb : β ∈ Icc 0 (1/2)) (ht : θ ∈ Icc 0 β) (u : ℝ) :
    phase s u β (s*sin θ - (s+u)*sin β) = θ := by
  have hh := (neg_nonpos.mpr pi_div_two_pos.le).trans ht.1
  have hl := angle_small hb
  rw [phase,coord,sub_add_cancel,mul_div_cancel_left₀ _ hs.ne',
    min_eq_left (sin_le_sin_of_le_of_le_pi_div_two hh hl ht.2),
    max_eq_right (angle_sin ⟨ht.1,ht.2.trans hb.2⟩)]
  exact arcsin_sin hh (ht.2.trans hl)

theorem phase_arc (hs : 0 < s)
    (hx : coord s u β x ∈ Icc 0 (s*sin β)) :
    s*sin (phase s u β x) = coord s u β x := by
  have hl := div_nonneg hx.1 hs.le
  have hu := (div_le_iff₀ hs).mpr (hx.2.trans_eq (mul_comm _ _))
  rw [phase,min_eq_left hu,max_eq_right hl,
    sin_arcsin (by linarith only [hl]) (hu.trans (sin_le_one _)),
    mul_div_cancel₀ _ hs.ne']

theorem velS_left (hs : 0 < s) (hx : x ≤ -((s+u)*sin β)) :
    velS s u β x = 1 - cos β := by
  rw [velS,phase_left hs hx,sub_zero,cos_zero,div_one]

theorem velB_left (hs : 0 < s) (hx : x ≤ -((s+u)*sin β)) :
    velB s u β x = (s+u)*sin β := by
  rw [velB,phase_left hs hx,sub_zero,cos_zero,div_one]

theorem velS_right (hs : 0 < s) (hb : β ∈ Icc 0 (1/2)) (hx : -(u*sin β) ≤ x) :
    velS s u β x = 0 := by
  rw [velS,phase_right hs hb hx,sub_self,cos_zero,sub_self,zero_div]

theorem velB_right (hs : 0 < s) (hb : β ∈ Icc 0 (1/2)) (hx : -(u*sin β) ≤ x) :
    velB s u β x = 0 := by
  rw [velB,phase_right hs hb hx,sub_self,sin_zero,mul_zero,zero_div]

theorem velS_arc (hs : 0 < s) (hb : β ∈ Icc 0 (1/2)) (ht : θ ∈ Icc 0 β) (u : ℝ) :
    velS s u β (s*sin θ - (s+u)*sin β) = (1-cos (β-θ))/cos θ := by
  rw [velS,phase_on_arc hs hb ht]

theorem velB_arc (hs : 0 < s) (hb : β ∈ Icc 0 (1/2)) (ht : θ ∈ Icc 0 β) (u : ℝ) :
    velB s u β (s*sin θ - (s+u)*sin β) = (s+u)*sin (β-θ)/cos θ := by
  rw [velB,phase_on_arc hs hb ht]

theorem velS_bounds (hb : β ∈ Icc 0 (1/2)) (s u x : ℝ) : velS s u β x ∈ Icc 0 1 := by
  have ht := phase_mem hb s u x
  have hc := cos_lower ⟨ht.1,ht.2.trans hb.2⟩
  have hd := cos_lower (show β - phase s u β x ∈ Icc 0 (1/2) from
    ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hb.2⟩)
  have hp := (by norm_num : (0:ℝ) < 1/2).trans_le hc
  exact ⟨div_nonneg (sub_nonneg.mpr (cos_le_one _)) hp.le,
    (div_le_one hp).mpr (by linarith only [hd,hc])⟩

theorem velB_bounds (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Icc 0 (1/2)) (x : ℝ) :
    velB s u β x ∈ Icc 0 (s+u) := by
  have ht := phase_mem hb s u x
  have hc := cos_lower ⟨ht.1,ht.2.trans hb.2⟩
  have hd : β - phase s u β x ∈ Icc 0 (1/2) :=
    ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hb.2⟩
  have hp := (by norm_num : (0:ℝ) < 1/2).trans_le hc
  exact ⟨div_nonneg (mul_nonneg (add_pos hs hu).le (angle_sin hd)) hp.le,
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left
      ((sin_le hd.1).trans (hd.2.trans hc)) (add_pos hs hu).le)⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
