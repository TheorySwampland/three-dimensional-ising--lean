module

public import UniqueCFT.Geometry.Repair.Jacobian
public import UniqueCFT.Geometry.Repair.Push
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The transformed common arc covers a uniformly weighted area.
The bound applies to arbitrary nonnegative measurable readings, with
no finiteness assumption and no change to the lattice measurement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real MeasureTheory RepairRadius
open scoped ENNReal

variable {N β : ℝ} (hN : 0 < N) (hb : β ∈ Ioc (0:ℝ) (1/100))
    {H : ℂ → ℝ≥0∞} (hH : Measurable H)

include hN hb hH in
theorem rectangle_area :
    (∫⁻ s in Icc (1/2:ℝ) 2, ∫⁻ t in Icc (β/2) (24*β),
      ENNReal.ofReal (N^2*β^2) *
        H (Complex.measurableEquivRealProd.symm (arcChart N (s,t)))) ≤
      64 * ∫⁻ z, H z := by
  let G (p : ℝ × ℝ) := H (Complex.measurableEquivRealProd.symm p)
  let F (p : ℝ × ℝ) := ENNReal.ofReal (N^2*β^2) * G (arcChart N p)
  have hm : Measurable F := measurable_const.mul
    ((hH.comp Complex.measurableEquivRealProd.symm.measurable).comp
      (continuous_iff_continuousAt.mpr fun p => (arcChart_deriv N p).continuousAt).measurable)
  have hu : (∫⁻ p in rectangle β, F p) =
      ∫⁻ s in Icc (1/2:ℝ) 2, ∫⁻ t in Icc (β/2) (24*β), F (s,t) := by
    change (∫⁻ p in Icc (1/2:ℝ) 2 ×ˢ Icc (β/2) (24*β), F p ∂volume.prod volume) = _
    rw [← Measure.prod_restrict,lintegral_prod F hm.aemeasurable]
  refine hu.ge.trans ?_
  have ha : MeasurableSet (rectangle β) := measurableSet_Icc.prod measurableSet_Icc
  have hd : ∀ p ∈ rectangle β, HasFDerivWithinAt (arcChart N) (arcDifferential N p)
      (rectangle β) p := fun p _ => (arcChart_deriv N p).hasFDerivWithinAt
  have hi := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ha hd (arcChart_inj hN hb) G
  have hG : (∫⁻ p in arcChart N '' rectangle β, G p) ≤ ∫⁻ z, H z := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    exact setLIntegral_le_lintegral _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hG bot_le)
  rw [hi,← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' ha fun p hp => ?_
  rw [← mul_assoc,← show ENNReal.ofReal 64 = 64 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (arcChart_lower hb N hp)) bot_le

private theorem chart_bend {r φ : ℝ} (N : ℝ) (hr : r ∈ Icc (2:ℝ) 4)
    (hb : β ∈ Ioc (0:ℝ) (1/100)) (hφ : φ ∈ Ioo 0 (2*β)) :
    N • bend ⟨r*sin (3*β-φ),r*(cos (3*β-φ)-1)⟩ =
      Complex.measurableEquivRealProd.symm (arcChart N (small r,theta r (3*β-φ))) := by
  rw [bend_tip hr (sweep_window (show β ∈ Ioc (0:ℝ) (1/3) from
    ⟨hb.1,by linarith only [hb.2]⟩) (Ioo_subset_Icc_self hφ))]
  change _ = (⟨N*small r*sin (theta r (3*β-φ)),N*small r*(cos (theta r (3*β-φ))-1)⟩ : ℂ)
  apply Complex.ext <;> simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,mul_assoc]

include hN hb hH in
theorem area :
    (∫⁻ r in Icc (2:ℝ) 4, ∫⁻ φ in Ioo 0 (2*β),
      ENNReal.ofReal (N^2*β^2) * H (N • bend ⟨r*sin (3*β-φ),r*(cos (3*β-φ)-1)⟩)) ≤
      2048 * ∫⁻ z, H z := by
  let F (s t : ℝ) := ENNReal.ofReal (N^2*β^2) *
    H (Complex.measurableEquivRealProd.symm (arcChart N (s,t)))
  let G (s : ℝ) := ∫⁻ t in Icc (β/2) (24*β), F s t
  calc
    _ ≤ 2 * ∫⁻ r in Icc (2:ℝ) 4, G (small r) := by
      rw [← lintegral_const_mul' _ _ (by norm_num)]
      refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
      refine le_trans ?_ (theta_push hr hb (F (small r)))
      refine setLIntegral_mono' measurableSet_Ioo fun φ hφ => ?_
      rw [chart_bend N hr hb hφ]
    _ ≤ 2 * (16 * ∫⁻ s in Icc (1/2:ℝ) 2, G s) :=
      mul_le_mul_of_nonneg_left (radius_push G) bot_le
    _ ≤ 2 * (16 * (64 * ∫⁻ z, H z)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rectangle_area hN hb hH) bot_le) bot_le
    _ = _ := by rw [← mul_assoc,← mul_assoc]; norm_num

end UniqueCFT.Geometry.RepairArc
end
