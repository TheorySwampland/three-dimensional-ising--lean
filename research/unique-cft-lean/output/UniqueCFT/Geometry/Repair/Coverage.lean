module

public import UniqueCFT.Geometry.Repair.Angle
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith

/-! Angular coverage of the short measurement interval. The full
change of variables uses the difference of two transformed normal
angles, since the origin of the angular test moves with the contact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real MeasureTheory Filter
open scoped ENNReal

variable {r β φ : ℝ} (hr : r ∈ Icc (2:ℝ) 4) (hb : β ∈ Ioc (0:ℝ) (1/3))

include hb in
theorem sweep_window (hφ : φ ∈ Icc 0 (2*β)) : 3*β-φ ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith only [hb.1,hφ.2],by linarith only [hb.2,hφ.1]⟩

include hb in
theorem sweep_deriv (r : ℝ) (hφ : φ ∈ Icc 0 (2*β)) :
    HasDerivAt (sweep r β) (thetaSpeed r (3*β-φ)) φ := by
  have h := ((theta_deriv r (sweep_window hb hφ)).comp φ
    ((hasDerivAt_id' φ).const_sub (3*β))).const_sub (theta r (3*β))
  simpa only [sweep,Function.comp_def,mul_neg_one,neg_neg] using! h

include hb in
theorem sweep_continuous (r : ℝ) : ContinuousOn (sweep r β) (Icc 0 (2*β)) :=
  fun _ hφ => (sweep_deriv hb r hφ).continuousAt.continuousWithinAt

include hb hr

theorem sweep_strict : StrictMonoOn (sweep r β) (Icc 0 (2*β)) := by
  intro φ hφ ψ hψ h
  exact sub_lt_sub_left (theta_strict hr (sweep_window hb hψ) (sweep_window hb hφ)
    (sub_lt_sub_left h _)) _

theorem sweep_bounds (hφ : φ ∈ Icc 0 (2*β)) :
    sweep r β φ ∈ Icc (φ/2) (8*φ) := by
  have hu : 3*β ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have he := theta_change hr (sweep_window hb hφ) hu (sub_le_self _ hφ.1)
  rw [sub_sub_cancel] at he
  exact ⟨by unfold sweep; linarith only [he.1],he.2⟩

theorem sweep_cover : Ioo 0 (β/2) ⊆ sweep r β '' Ioo 0 (2*β) := by
  have hp : 0 ≤ 2*β := by linarith only [hb.1]
  rw [(sweep_continuous hb r).image_Ioo_of_strictMonoOn hp (sweep_strict hr hb)]
  have hz : sweep r β 0 = 0 := by simp [sweep]
  rw [hz]
  exact Ioo_subset_Ioo_right (by linarith only [hb.1,
    (sweep_bounds hr hb (show 2*β ∈ Icc 0 (2*β) from ⟨hp,le_rfl⟩)).1])

theorem sweep_lintegral (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo 0 (β/2), f t) ≤ 8 * ∫⁻ φ in Ioo 0 (2*β), f (sweep r β φ) := by
  refine (lintegral_mono_set (sweep_cover hr hb)).trans ?_
  have hd (t : ℝ) (ht : t ∈ Ioo 0 (2*β)) : HasDerivWithinAt (sweep r β)
      (thetaSpeed r (3*β-t)) (Ioo 0 (2*β)) t :=
    (sweep_deriv hb r (Ioo_subset_Icc_self ht)).hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hd
    ((sweep_strict hr hb).monotoneOn.mono Ioo_subset_Icc_self),
    ← lintegral_const_mul' 8 _ (by norm_num)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  apply mul_le_mul_of_nonneg_right _ bot_le
  exact (ENNReal.ofReal_le_ofReal
    (thetaSpeed_bounds hr (sweep_window hb (Ioo_subset_Icc_self hφ))).2).trans_eq (by norm_num)

theorem sweep_integral {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (hi : IntegrableOn (fun φ => f (sweep r β φ)) (Ioo 0 (2*β))) :
    (∫ t in Ioo 0 (β/2), f t) ≤ 8 * ∫ φ in Ioo 0 (2*β), f (sweep r β φ) := by
  have hp : 0 ≤ 8 * ∫ φ in Ioo 0 (2*β), f (sweep r β φ) :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => hf _)
  by_cases h : IntegrableOn f (Ioo 0 (β/2))
  · rw [← ENNReal.ofReal_le_ofReal_iff hp,ofReal_integral_eq_lintegral_ofReal h (.of_forall hf),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => hf _)]
    simpa using sweep_lintegral hr hb (fun t => ENNReal.ofReal (f t))
  rw [integral_undef h]
  exact hp

end UniqueCFT.Geometry.RepairArc
end
