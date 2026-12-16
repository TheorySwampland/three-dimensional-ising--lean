module

public import UniqueCFT.Lattice.Inner.Polygon.RectangleEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous time bound for the ordinary arm, the short tangent
disks and the arm at the outer radius of the annulus. All three shifts
lie above b/10000, so smoothing costs at most a single factor b^(-1/8). -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Real Set QFTModel.Ising3D
open UniqueCFT.Selection.Loop UniqueCFT.Selection.FiniteArm
open UniqueCFT.Selection.FiniteArm.PolygonLabel

def depthRatio (b : ℝ) := b^(3/4:ℝ)/10000

def supply (ν : CriticalState) (b x : ℝ) :=
  b^(-(1/8):ℝ) + shiftedArm ν (1/1000) x + shiftedArm ν (depthRatio b) x + shiftedArm ν 2 x

variable {α b w : ℝ}

theorem depthRatio_bounds (hb : b ∈ Ioc 0 1) : depthRatio b ∈ Icc (b/10000) 2 := by
  have hc := rpow_le_one hb.1.le hb.2 (by norm_num : 0 ≤ (3/4:ℝ))
  unfold depthRatio
  exact ⟨div_le_div_of_nonneg_right (self_le_rpow_of_le_one hb.1.le hb.2 (by norm_num))
    (by norm_num),by linarith only [hc]⟩

private theorem shift_factor (ha : α ≤ 1/8) (hb : b ∈ Ioc 0 1) :
    exp (α * (log 10000 - log b)) ≤ 10000 * b ^ (-(1/8):ℝ) := by
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 10000)
  have he : exp (α * log 10000) ≤ 10000 :=
    (exp_le_exp.mpr (mul_le_of_le_one_left hl
      (by linarith only [ha] : α ≤ 1))).trans_eq (exp_log (by norm_num))
  have hx : exp (-(α * log b)) ≤ b ^ (-(1/8):ℝ) := by
    rw [mul_comm α,← mul_neg,← rpow_def_of_pos hb.1]
    exact rpow_le_rpow_of_exponent_ge hb.1 hb.2 (neg_le_neg ha)
  rw [mul_sub,sub_eq_add_neg,exp_add]
  exact mul_le_mul he hx (exp_pos _).le (by norm_num)

private theorem shift_supply (ν : CriticalState) (hα : 0 < α) (ha : α ≤ 1/8)
    (hb : b ∈ Ioc 0 1) (hw : w ∈ Icc (b/10000) 2) (t : ℝ) :
    smooth α (shiftedArm ν w) t ≤ 10000*b^(-(1/8):ℝ)*armReading ν α 1 t := by
  have hp := div_pos hb.1 (by norm_num : (0:ℝ) < 10000)
  have hu : |log w| ≤ log 10000 - log b := by
    have hl := log_le_log hp hw.1
    rw [log_div hb.1.ne' (by norm_num)] at hl
    have ht := log_le_log (hp.trans_le hw.1)
      (hw.2.trans (by norm_num : (2:ℝ) ≤ 10000))
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [ht,log_nonpos hb.1.le hb.2]⟩
  have he := (latticeSecant.weighted ν hα zero_lt_one t).shift_le hα
    (latticeSecant.measurable ν zero_le_one)
    (fun s => (latticeSecant.bounds ν zero_lt_one s).1) hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (shift_factor ha hb) (unit_reading_nonneg ν hα t))
  simpa only [shiftedArm,armReading,smooth,add_right_comm t (log w)] using he

theorem supply_nonneg (ν : CriticalState) (hb : 0 < b) (x : ℝ) : 0 ≤ supply ν b x := by
  have hp (w : ℝ) : 0 ≤ shiftedArm ν w x := (latticeSecant.bounds ν zero_lt_one _).1
  exact add_nonneg (add_nonneg (add_nonneg (rpow_nonneg hb.le _) (hp _)) (hp _)) (hp _)

theorem supply_smooth (ν : CriticalState) (hα : 0 < α) (ha : α ≤ 1/8)
    (hb : b ∈ Ioc 0 1) (t : ℝ) :
    Weighted α (supply ν b) t ∧
      smooth α (supply ν b) t ≤ 50000*b^(-(1/8):ℝ)*(1+armReading ν α 1 t) := by
  have h₀ := weighted_const hα (b^(-(1/8):ℝ)) t
  have h₁ := shiftedArm_weighted ν hα (1/1000) t
  have h₂ := shiftedArm_weighted ν hα (depthRatio b) t
  have h₃ := shiftedArm_weighted ν hα 2 t
  refine ⟨((h₀.add h₁).add h₂).add h₃,?_⟩
  unfold supply
  rw [smooth_add ((h₀.add h₁).add h₂) h₃,smooth_add (h₀.add h₁) h₂,
    smooth_add h₀ h₁,smooth_constant hα]
  have h₄ := shift_supply ν hα ha hb
    (show (1/1000:ℝ) ∈ Icc (b/10000) 2 from ⟨by linarith only [hb.2],by norm_num⟩) t
  have h₅ := shift_supply ν hα ha hb (depthRatio_bounds hb) t
  have h₆ := shift_supply ν hα ha hb
    (show (2:ℝ) ∈ Icc (b/10000) 2 from ⟨by linarith only [hb.2],le_rfl⟩) t
  have h₇ := rpow_nonneg hb.1.le (-(1/8):ℝ)
  linarith only [h₄,h₅,h₆,h₇,mul_nonneg h₇ (unit_reading_nonneg ν hα t)]

end UniqueCFT.Entropy.Sweep.Inner.Far
end
