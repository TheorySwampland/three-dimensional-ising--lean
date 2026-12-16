module

public import UniqueCFT.Lattice.Loop.ForceSingle
public import UniqueCFT.Selection.PotentialSectorBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The annulus and the power correction in the isolated-wedge
estimate sum to the measured cap price. Both pieces are integrable
under the physical exponential time average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion

variable (ν : CriticalState) {α c β : ℝ}

def farLog (c β t : ℝ) :=
  ∫ θ in Ioo 0 (π / 2), farCharge c β 1 θ * Inner.fullProfile (planeEntropy ν) (exp t) θ

theorem farLog_nonneg (c : ℝ) (hβ : 0 < β) (t : ℝ) : 0 ≤ farLog ν c β t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact mul_nonneg (farCharge.nonneg c hβ hθ.1 zero_le_one) (fullProfile_nonneg ν (exp_pos _) hθ)

theorem smallCharge_nonneg (hb : β ∈ Ioo 0 π) (t : ℝ) :
    0 ≤ smallCharge (planeEntropy ν) β t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact mul_nonneg (Sector.growth_nonneg hθ.1.le) (charge_nonneg (planeStripEntropy ν)
    (exp_pos _) ⟨hθ.1,by linarith only [hθ.2,hb.1,hb.2]⟩)

theorem cap_finite {w : ℝ → ℝ} {D : ℝ} (hw : Measurable w) (hα : 0 < α)
    (hd : ∀ θ ∈ Ioo 0 (π/2), 0 ≤ w θ ∧ w θ ≤ D) (t : ℝ) :
    Integrable (fun z => w z.2 * capSignal ν α t z) capLaw := by
  apply ((capSignal_integrable ν hα t).const_mul D).mono_nonneg
    (((hw.comp measurable_snd).mul (capSignal_measurable ν α t)).aestronglyMeasurable)
  · filter_upwards [capSignal_nonneg ν hα t, Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioo)] with z hz ht
    exact mul_nonneg (hd _ ht).1 hz.2
  · filter_upwards [capSignal_nonneg ν hα t, Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioo)] with z hz ht
    exact mul_le_mul_of_nonneg_right (hd _ ht).2 hz.2

private theorem far_finite (hα : 0 < α) (hc : 0 < c) (hβ : 0 < β) (t : ℝ) :
    Integrable (fun z => farCharge c β 1 z.2 * capSignal ν α t z) capLaw := by
  apply cap_finite ν (D := 1/c) _ hα _ t
  · unfold farCharge farEnd
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      ((measurable_const.div measurable_id).mul_const _) measurable_const
  · intro θ hθ
    refine ⟨farCharge.nonneg c hβ hθ.1 zero_le_one,?_⟩
    unfold farCharge
    split
    next h =>
      rw [mul_one,div_le_div_iff₀ hθ.1 hc,one_mul,mul_comm]
      simpa only [mul_one] using (farCharge.region hβ hc le_rfl).mp h
    exact (one_div_pos.mpr hc).le

private theorem near_finite (hα : 0 < α) (hT : β / 4 ≤ 1) (t : ℝ) :
    Integrable (fun z => nearCharge (1/12) β 1 z.2 * capSignal ν α t z) capLaw := by
  apply cap_finite ν (D := 1) _ hα _ t
  · unfold nearCharge
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_id.pow_const _) measurable_const
  · intro θ hθ
    refine ⟨nearCharge.nonneg _ _ _ hθ.1,?_⟩
    unfold nearCharge
    rw [mul_one]
    split
    next h => exact Sector.growth_le_one ⟨hθ.1,h.trans hT⟩
    exact zero_le_one

private theorem far_eq (β c α t v : ℝ) :
    (∫ θ in Ioo 0 (π / 2), farCharge c β 1 θ * capSignal ν α t (v,θ)) =
      timeKernel α v * farLog ν c β (t+v) := by
  simp only [farLog,capSignal,mul_left_comm (farCharge c β 1 _) (timeKernel α _),integral_const_mul]

private theorem near_eq (hb : β ∈ Ioo 0 π) (α t v : ℝ) :
    (∫ θ in Ioo 0 (π / 2), nearCharge (1/12) β 1 θ * capSignal ν α t (v,θ)) =
      2 * (timeKernel α v * smallCharge (planeEntropy ν) β (t+v)) := by
  have hs : Ioc 0 (β/4) ⊆ Ioo 0 (π/2) :=
    fun _ hx => ⟨hx.1,by linarith only [hx.2,hb.1,hb.2]⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hs,
    smallCharge, ←integral_const_mul, ←integral_const_mul]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [nearCharge,mul_one,ite_eq_left hθ.2,capSignal,Inner.fullProfile,Sector.growth]
    ring
  · intro θ hθ
    rw [nearCharge,mul_one,ite_eq_right (fun h => hθ.2 ⟨hθ.1.1,h⟩),zero_mul]

theorem tipMean_parts (hα : 0 < α) (hc : 0 < c) (hb : β ∈ Ioo 0 π)
    (hT : β / 4 ≤ 1) (t : ℝ) :
    Weighted α (farLog ν c β) t ∧ Weighted α (smallCharge (planeEntropy ν) β) t ∧
    tipMean ν α c β t = smooth α (farLog ν c β) t +
      2 * smooth α (smallCharge (planeEntropy ν) β) t := by
  have hf := far_finite ν hα hc hb.1 t
  have hn := near_finite ν hα hT t
  refine ⟨hf.integral_prod_left.congr (.of_forall (far_eq ν β c α t)),?_,?_⟩
  · apply (hn.integral_prod_left.div_const 2).congr
    exact .of_forall fun v => (congrArg (· / 2) (near_eq ν hb α t v)).trans
      (mul_div_cancel_left₀ _ two_ne_zero)
  · simp only [tipMean,capCharge,add_mul]
    rw [integral_add hf hn, integral_prod _ hf, integral_prod _ hn]
    simp only [far_eq ν,near_eq ν hb,integral_const_mul,smooth]

end UniqueCFT.Selection.Loop
end
