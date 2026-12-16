module

public import UniqueCFT.Lattice.Inner.Far.SectorWindow
public import UniqueCFT.Lattice.Inner.Far.Shell
public import UniqueCFT.Entropy.Inner.Far.Wing
public import UniqueCFT.Selection.PotentialWeight
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a doubling interval the whole signed angular entry costs at
most one terminal arm. The positive price of the column is counted
separately and the far term keeps its own time integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Metric Real UniqueCFT.Entropy.Sweep.Inner.Polygon QFTModel.Ising3D
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion

variable (ν : CriticalState) {β b θ m t : ℝ}


theorem far_interval (hβ : β ∈ Ioc (0:ℝ) (1/1000000)) (x : ℝ) :
    IntegrableOn (farLog ν (1/128) β) (Icc x (x+log 2)) := by
  have hf := (tipMean_parts ν zero_lt_one (by norm_num : (0:ℝ) < 1/128)
    ⟨hβ.1, by linarith only [pi_gt_three,hβ.2]⟩ (by linarith only [hβ.2]) 0).1
  have he : x ≤ x+log 2 := le_add_of_nonneg_right (log_nonneg (by norm_num))
  have hi : IntervalIntegrable (fun s => timeKernel 1 s * farLog ν (1/128) β s) volume x (x+log 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le he]
    simp only [Weighted,zero_add] at hf
    exact hf.integrableOn
  have hc : Continuous (fun s => (timeKernel 1 s)⁻¹) :=
    (continuous_timeKernel 1).inv₀ (fun s => (timeKernel_pos zero_lt_one s).ne')
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le he]
  simpa only [inv_mul_cancel_left₀ (timeKernel_pos zero_lt_one _).ne'] using
    hi.continuousOn_mul hc.continuousOn

theorem radial_log_window (f : ℝ → ℝ) (x : ℝ)
    (hi : IntegrableOn (fun r => r*f r) (Icc (exp x) (2*exp x))) :
    IntegrableOn (fun s => (exp s)^2 * f (exp s)) (Icc x (x+log 2)) ∧
      (∫ s in Icc x (x+log 2), (exp s)^2 * f (exp s)) =
        ∫ r in Icc (exp x) (2*exp x), r * f r := by
  have he : exp '' Icc x (x+log 2) = Icc (exp x) (2*exp x) := by
    rw [continuous_exp.image_Icc_of_strictMono exp_strictMono,exp_add,
      exp_log (by norm_num : (0:ℝ) < 2),mul_comm (exp x)]
  have hd (s : ℝ) (_ : s ∈ Icc x (x+log 2)) : HasDerivWithinAt exp (exp s) (Icc x (x+log 2)) s :=
    (hasDerivAt_exp s).hasDerivWithinAt
  have hu : (fun s => |exp s| • (exp s * f (exp s))) = fun s => (exp s)^2 * f (exp s) := by
    funext s
    rw [smul_eq_mul,abs_of_pos (exp_pos _),sq,mul_assoc]
  rw [← he] at hi ⊢
  rw [← hu]
  exact ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
    exp_strictMono.injective.injOn (fun r => r*f r)).mp hi,
    (integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd
      exp_strictMono.injective.injOn (fun r => r*f r)).symm⟩

theorem shell_window (hβ : β ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc 0 (β/4))
    (x G : ℝ)
    (hg : IntegrableOn (fun r => r * columnGap (planeEntropy ν) β b r)
      (Icc (exp x) (2*exp x)))
    (hh : (∫ r in Icc (exp x) (2*exp x), r * columnGap (planeEntropy ν) β b r) ≤ G) :
    (∫ s in Icc x (x+log 2), shellLog (planeEntropy ν) (armLength 8) β b s) ≤
      2*b*(G + excess (planeEntropy ν) (2*exp x) ((8*reach b)*(2*exp x))) +
        (2*b*(8/β))*(∫ s in Icc x (x+log 2), farLog ν (1/128) β s) := by
  have hm : 0 ≤ 8*reach b := mul_nonneg (by norm_num) (rpow_nonneg hb.1.le _)
  obtain ⟨ha,he⟩ := wing (planeStripEntropy ν) (exp_pos x)
    (le_mul_of_one_le_left (exp_pos x).le one_le_two) hm (tilt b) (3*β/8) (skew β)
  obtain ⟨hi,hc⟩ := radial_log_window _ x hg
  obtain ⟨hj,hw⟩ := radial_log_window _ x ha
  have hk := (far_interval ν hβ x).const_mul (8/β)
  have hz := Integrable.add (Integrable.add hi hj) hk
  have hu := integral_mono (shell_integrable_time ν hβ hb x (x+log 2))
    (Integrable.const_mul hz (2*b)) (fun s => shell_bound ν hβ hb s)
  simp only [Pi.add_apply] at hu
  have hsum : IntegrableOn (fun s => (exp s)^2 * columnGap (planeEntropy ν) β b (exp s) +
      (exp s)^2 * arcEntry (planeEntropy ν) (8*reach b) (tilt b) (3*β/8) (skew β) (exp s))
      (Icc x (x+log 2)) := hi.add hj
  rw [integral_const_mul,integral_add hsum hk,integral_add hi hj,integral_const_mul,
    hc,hw] at hu
  refine hu.trans ?_
  rw [mul_add (2*b) (_+_),←mul_assoc (2*b) (8/β)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hh he)
    (mul_nonneg zero_le_two hb.1.le)) _

end UniqueCFT.Entropy.Sweep.Inner.Far
end
