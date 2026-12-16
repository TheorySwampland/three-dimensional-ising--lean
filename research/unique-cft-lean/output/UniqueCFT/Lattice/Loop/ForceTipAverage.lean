module

public import UniqueCFT.Lattice.Loop.ForceTip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Angular averaging of the single-wedge estimate. The sector used
to control an opening β has parameter 2β. Doubling the aperture
changes the cap remainder by at most a factor of two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D

variable (ν : CriticalState) {α ε p c : ℝ}

theorem cap_double (hp : 0 < p) (hε : 0 < ε) {θ : ℝ} (hθ : 0 < θ) :
    capWeight p (2*ε) θ ≤ 2 * capWeight p ε θ := by
  have hl : θ / (2*ε) ≤ θ / ε :=
    div_le_div_of_nonneg_left hθ.le hε (by linarith only [hε])
  unfold capWeight
  rw [mul_min_of_nonneg _ _ two_pos.le]
  apply le_min
  · exact (min_le_left _ _).trans ((rpow_le_rpow (by positivity) hl hp.le).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  rw [←mul_div_assoc]
  exact min_le_right _ _

theorem capMean_double (hα : 0 < α) (hp : 0 < p) (hε : 0 < ε) (t : ℝ) :
    capMean ν α p (2*ε) t ≤ 2 * capMean ν α p ε t := by
  unfold capMean
  rw [←integral_const_mul]
  apply integral_mono_ae (capMean_integrable ν hα hp (mul_pos two_pos hε) t)
    ((capMean_integrable ν hα hp hε t).const_mul _)
  filter_upwards [capSignal_nonneg ν hα t] with z hz
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (cap_double hp hε hz.1) hz.2

theorem tipMean_average (hα : 0 < α) (hp : 0 < p) (hp' : p ≤ 1/12)
    (hc : 0 < c) (hc' : c ≤ 1) (hε : 0 < ε) (t : ℝ) :
    IntegrableOn (fun u => workDensity p u * tipMean ν α c (ε*u) t) (Ioc 0 1) ∧
    (∫ u in Ioc 0 1, workDensity p u * tipMean ν α c (ε*u) t) ≤
      chargeFactor p c (1/12) ε * capMean ν α p ε t := by
  obtain ⟨hj,hl⟩ := capCharge.joint hp (hp'.trans_lt (by norm_num)) hp' hc hc' hε
    measurable_snd (capSignal_measurable ν α t) (capSignal_nonneg ν hα t)
    (capMean_integrable ν hα hp hε t)
  rw [intervalIntegral.integral_of_le zero_le_one] at hl
  have he : (fun u => workDensity p u * tipMean ν α c (ε*u) t) =ᵐ[volume.restrict (Ioc 0 1)]
      (fun u => ∫ z, workDensity p u * capCharge c (1/12) ε u z.2 * capSignal ν α t z ∂capLaw) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [tipMean_product ν hc hε hu,mul_assoc (workDensity p _),integral_const_mul]
  exact ⟨hj.integral_prod_left.congr he.symm,(integral_congr_ae he).le.trans hl⟩

theorem tipMean_average_double (hα : 0 < α) (hp : 0 < p) (hp' : p ≤ 1/12)
    (hc : 0 < c) (hc' : c ≤ 1) (hε : 0 < ε) (t : ℝ) :
    IntegrableOn (fun u => workDensity p u * tipMean ν α c (2*(ε*u)) t) (Ioc 0 1) ∧
    (∫ u in Ioc 0 1, workDensity p u * tipMean ν α c (2*(ε*u)) t) ≤
      (8/c^2 + 4) * (p + ε ^ (1/12:ℝ)) * capMean ν α p ε t := by
  obtain ⟨hi,hl⟩ := tipMean_average ν hα hp hp' hc hc' (mul_pos two_pos hε) t
  simp only [← mul_assoc (2:ℝ) ε]
  have hn : 0 ≤ chargeFactor p c (1/12) (2*ε) := by unfold chargeFactor; positivity
  refine ⟨hi,hl.trans ((mul_le_mul_of_nonneg_left (capMean_double ν hα hp hε t) hn).trans ?_)⟩
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (capMean_nonneg ν hα _ hε t)
  unfold chargeFactor
  rw [mul_rpow two_pos.le hε.le]
  have he : (2:ℝ) ^ (1/12:ℝ) ≤ 2 := rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hs : 0 ≤ 8 / c^2 * ε ^ (1/12:ℝ) := by positivity
  simp only [div_eq_mul_inv] at *
  linarith only [mul_le_mul_of_nonneg_right he (rpow_nonneg hε.le (1/12:ℝ)),hp,hs]

end UniqueCFT.Selection.Loop
end
