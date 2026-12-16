module

public import UniqueCFT.Entropy.Loop.Fillet.VelocityIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Absolute velocities on the two parts of the moving boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory

variable {s u β : ℝ} {G j : ℝ → ℝ}

theorem velS_le_tan_mul_velB (hs : 0 < s) (hu : 0 < u)
    (hb : β ∈ Ioc 0 (1/2:ℝ)) (x : ℝ) :
    velS s u β x ≤ tan (β/2)/(s+u) * velB s u β x := by
  have hpos := add_pos hs hu
  have hb' := Ioc_subset_Icc_self hb
  have hp := phase_mem hb' s u x
  have ht : β-phase s u β x ∈ Icc 0 (1/2:ℝ) :=
    ⟨sub_nonneg.mpr hp.2,(sub_le_self _ hp.1).trans hb.2⟩
  have htan := strictMonoOn_tan.monotoneOn (half_mem ht) (half_mem hb')
    (div_le_div_of_nonneg_right (sub_le_self _ hp.1) zero_le_two)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right htan hpos.le) (velB_bounds hs hu hb' x).1)
  have hc := (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower ⟨hp.1,hp.2.trans hb.2⟩)
  rw [velS,velB,half_weight ht]
  field_simp

namespace Reading

variable (h : Reading s u β G j) (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hj : IntegrableOn j (Ioi 0))

include h hs hu hb hj

theorem abs_velB :
    (∫ x in Iio 0, |velB s u β x * G x|) = (s+u) * ∫ y in Ioi 0, |j y| := by
  have he (x : ℝ) := (velB_bounds hs hu (Ioc_subset_Icc_self hb) x).1
  simp only [abs_mul,abs_of_nonneg (he _)]
  exact (h.abs.velB_integral hs hu hb hj.abs).2

theorem abs_velS :
    (∫ x in Iio 0, |velS s u β x * G x|) ≤ tan (β/2) * ∫ y in Ioi 0, |j y| := by
  have hi := (h.velS_integral hs hu hb hj).1.abs
  have ht := (h.velB_integral hs hu hb hj).1.abs
  apply (integral_mono hi (ht.const_mul (tan (β/2)/(s+u))) ?_).trans_eq
  · rw [integral_const_mul,h.abs_velB hs hu hb hj]
    have hpos := add_pos hs hu
    field_simp
  intro x
  have hb' := Ioc_subset_Icc_self hb
  simp only [abs_mul,abs_of_nonneg (velS_bounds hb' s u x).1,
    abs_of_nonneg (velB_bounds hs hu hb' x).1,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (velS_le_tan_mul_velB hs hu hb x) (abs_nonneg _)

end Reading

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
