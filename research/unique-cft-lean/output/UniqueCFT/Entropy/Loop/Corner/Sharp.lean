module

public import UniqueCFT.Entropy.Loop.Corner.Half
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The zero-radius convex shoulder is a sharp corner. The associated
edge pressure is nonnegative and decreases along the horizontal ray. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open MeasureTheory Set TwoSided Real

variable {S : Finset Site → ℝ} {M β y : ℝ}

theorem abscissa_zero_radius (hβ : β ∈ Ioo 0 π) (hy : 0 < y) :
    sin β * abscissa 0 β y = cos β * y := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hβ.1)
    (by linarith only [hβ.2] : β/2 < π/2)
  have hc : cos β ≠ -1 := by
    rw [← cos_pi]
    exact (strictAntiOn_cos ⟨hβ.1.le,hβ.2.le⟩ ⟨pi_pos.le,le_rfl⟩ hβ.2).ne'
  have he : ¬ y ≤ (2*0-y)*tan (β/2)^2 :=
    not_le.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith only [hy])
      (sq_nonneg _)).trans_lt hy)
  rw [abscissa,reach,ite_eq_right he,tangent,
    sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
    cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq β hc]
  field_simp
  ring

theorem sharp_eq_left (hβ : β ∈ Ioo 0 π) : sharp β = left 0 β := by
  ext z
  simp only [sharp,left,mem_ofPred_eq]
  apply and_congr_right
  intro hz
  conv_rhs =>
    rw [← mul_lt_mul_iff_right₀ (sin_pos_of_pos_of_lt_pi hβ.1 hβ.2),mul_neg,
      abscissa_zero_radius hβ (neg_pos.mpr hz),mul_neg,neg_neg]

theorem O_nonneg (hs : Submodular S) (hm : SiteBound S M) (β x : ℝ) :
    0 ≤ O S β x := by
  let z : ℂ := x
  let D := (fun w => rotation (-1) w + (z+z)) ⁻¹' sharp β
  have hd : MeasurableSet D :=
    (measurable_sharp β).preimage ((rotation (-1)).continuous.measurable.add measurable_const)
  have hi : D ⊆ (sharp β)ᶜ := by
    intro w hw h
    have hn : (rotation (-1) w + (z+z)).im < 0 := hw.1
    simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul,Complex.add_im,
      Complex.neg_im,z,Complex.ofReal_im] at hn
    linarith only [hn,h.1]
  have ht := pressure_antitone hs hm hd (measurable_sharp β).compl hi z
  have he := pressure_motion (A := D) (B := sharp β) S (-1) (z+z) (fun _ => Iff.rfl) z
  rw [show rotation (-1) z + (z+z) = z by simp [rotation_apply]] at he
  rw [pressure_compl,← he] at ht
  exact neg_le_self_iff.mp ht

theorem O_antitone (hs : Submodular S) (hm : SiteBound S M)
    (hβ : β ∈ Ioo 0 π) : Antitone (O S β) := by
  intro x y hxy
  let z := ((y-x : ℝ) : ℂ)
  let D := (fun w => w+z) ⁻¹' sharp β
  have hd : MeasurableSet D := (measurable_sharp β).preimage (measurable_id.add measurable_const)
  have hu : sharp β ⊆ D := by
    intro w hw
    simp only [D,mem_preimage,z,sharp,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,
      add_zero,Complex.add_re,Complex.ofReal_re]
    exact ⟨hw.1,hw.2.trans_le (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sub_nonneg.mpr hxy)) (sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).le)⟩
  have he := pressure_translate (A := D) (B := sharp β) S z (fun _ => Iff.rfl) (x : ℂ)
  rw [show (x:ℂ) + z = y by simp [z]] at he
  exact he.le.trans (pressure_antitone hs hm (measurable_sharp β) hd hu _)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
