module

public import UniqueCFT.Entropy.Inner.Far.Debit
public import UniqueCFT.Lattice.Loop.ForceTip
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A full straight arm covers the root drop at every angle
separated from the two ends. The angular price is extended by zero
to the line, so rotating the test does not increase its total mass. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Metric Real UniqueCFT.Entropy.Sweep.Inner.Polygon QFTModel.Ising3D
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion

variable (ν : CriticalState) {β b θ m t : ℝ}


def halfTerm (β t : ℝ) :=
  (Ioc 0 (π/2)).indicator (fun θ => farCharge (1/128) β 1 θ *
    fullProfile (planeEntropy ν) (exp t) θ)

def armTerm (β t θ : ℝ) :=
  β⁻¹ * (halfTerm ν β t θ + halfTerm ν β t (π-θ))

theorem halfTerm_nonneg (hβ : 0 < β) (t θ : ℝ) : 0 ≤ halfTerm ν β t θ := by
  by_cases h : θ ∈ Ioc (0:ℝ) (π/2)
  · rw [halfTerm,indicator_of_mem h]
    exact mul_nonneg (farCharge.nonneg _ hβ h.1 zero_le_one)
      (mul_nonneg zero_le_two (charge_nonneg (planeStripEntropy ν) (exp_pos _)
        ⟨h.1,h.2.trans_lt (half_lt_self pi_pos)⟩))
  rw [halfTerm,indicator_of_notMem h]

theorem halfTerm_integrable (hβ : 0 < β) (t : ℝ) : Integrable (halfTerm ν β t) := by
  have hm : Measurable (fun θ => farCharge (1/128) β 1 θ) := by
    unfold farCharge farEnd
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      ((measurable_const.div measurable_id).mul_const _) measurable_const
  have hi := (charge_integrable (planeStripEntropy ν) (exp t) (π/2)).const_mul 2
  rw [halfTerm,integrable_indicator_iff measurableSet_Ioc]
  apply hi.bdd_mul hm.aestronglyMeasurable (c := (128:ℝ))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  rw [Real.norm_of_nonneg (farCharge.nonneg _ hβ hθ.1 zero_le_one)]
  unfold farCharge
  split
  next h =>
    have hh := (farCharge.region hβ (by norm_num : (0:ℝ) < 1/128) le_rfl).mp h
    rw [mul_one,div_le_iff₀ hθ.1]
    linarith only [hh]
  norm_num

theorem halfTerm_mass (β t : ℝ) :
    (∫ θ, halfTerm ν β t θ) = farLog ν (1/128) β t := by
  rw [halfTerm, integral_indicator measurableSet_Ioc, integral_Ioc_eq_integral_Ioo, farLog]

theorem armTerm_nonneg (hβ : 0 < β) (t θ : ℝ) : 0 ≤ armTerm ν β t θ :=
  mul_nonneg (inv_nonneg.mpr hβ.le)
    (add_nonneg (halfTerm_nonneg ν hβ t _) (halfTerm_nonneg ν hβ t _))

theorem armTerm_integrable (hβ : 0 < β) (t : ℝ) : Integrable (armTerm ν β t) := by
  have hi := halfTerm_integrable ν hβ t
  have hj := (volume.measurePreserving_sub_left π).integrable_comp_of_integrable hi
  exact Integrable.const_mul (Integrable.add hi hj) _

theorem armTerm_mass (hβ : 0 < β) (t : ℝ) :
    (∫ θ, armTerm ν β t θ) = 2 / β * farLog ν (1/128) β t := by
  have hi := halfTerm_integrable ν hβ t
  have hj : Integrable (fun θ => halfTerm ν β t (π-θ)) :=
    (volume.measurePreserving_sub_left π).integrable_comp_of_integrable hi
  unfold armTerm
  rw [integral_const_mul, integral_add hi hj, integral_sub_left_eq_self,halfTerm_mass]
  ring

theorem halfTerm_covers (hβ : 0 < β) (hm : 0 ≤ m) (hθ : θ ∈ Icc (β/128) (π/2))
    (t : ℝ) :
    (exp t)^2 * capDrop (planeEntropy ν) (exp t) m θ ≤ β⁻¹ * halfTerm ν β t θ := by
  have hh : θ ∈ Ioc 0 (π/2) := ⟨by linarith only [hβ,hθ.1],hθ.2⟩
  have ht : θ ∈ Ioo 0 π := ⟨hh.1,hh.2.trans_lt (half_lt_self pi_pos)⟩
  have hu := (farCharge.region (θ := θ) hβ (by norm_num : (0:ℝ) < 1/128)
    (show (1:ℝ) ≤ 1 by exact le_rfl)).mpr (by linarith only [hθ.1])
  have hc := charge_le (planeStripEntropy ν) (exp_pos t) hm ht
  have hs : θ ≤ 2 * sin θ := by
    have h₁ : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
    linarith only [mul_le_mul_of_nonneg_right h₁ hh.1.le,mul_le_sin hh.1.le hh.2]
  have hd := mul_nonneg (sq_nonneg (exp t)) (capDrop_nonneg (planeStripEntropy ν).submod
    (planeStripEntropy ν).site (exp_pos t) hm ht)
  rw [halfTerm,indicator_of_mem hh,farCharge,ite_eq_left hu,mul_one,← mul_assoc,
    ← mul_div_assoc,inv_mul_cancel₀ hβ.ne',one_div,le_inv_mul_iff₀ hh.1,fullProfile]
  linarith only [hc,mul_le_mul_of_nonneg_right hs hd]

theorem armTerm_covers (hβ : 0 < β) (hm : 0 ≤ m)
    (hθ : θ ∈ Icc (β/128) (π - β/128)) (t : ℝ) :
    (exp t)^2 * capDrop (planeEntropy ν) (exp t) m θ ≤ armTerm ν β t θ := by
  rw [armTerm,mul_add]
  rcases le_total θ (π/2) with ha|ha
  · exact (halfTerm_covers ν hβ hm ⟨hθ.1,ha⟩ t).trans
      (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hβ.le) (halfTerm_nonneg ν hβ _ _)))
  rw [← capDrop_reflect (planeEntropy_horizontalFlip ν)]
  exact (halfTerm_covers ν hβ hm
    ⟨by linarith only [hθ.2],by linarith only [ha]⟩ t).trans
      (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hβ.le) (halfTerm_nonneg ν hβ _ _)))

end UniqueCFT.Entropy.Sweep.Inner.Far
end
