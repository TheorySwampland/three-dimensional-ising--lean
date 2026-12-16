module

public import UniqueCFT.Lattice.Inner.Far.Density
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Four changes of angle suffice to cover every direction on the
disk. Each map on the line has slope plus or minus one, including
the second representative of the lower outgoing test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Metric Real UniqueCFT.Entropy.Sweep.Inner.Polygon QFTModel.Ising3D
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion

variable (ν : CriticalState) {β b θ m t : ℝ}


def fullPay (β b t θ : ℝ) :=
  armTerm ν β t (θ - tilt b) + armTerm ν β t (3*β/8 - θ) +
    armTerm ν β t (-skew β - θ) + armTerm ν β t ((2*π-skew β) - θ)

theorem fullPay_parts (hβ : 0 < β) (b t θ : ℝ) :
    0 ≤ fullPay ν β b t θ ∧
    armTerm ν β t (θ - tilt b) ≤ fullPay ν β b t θ ∧
    armTerm ν β t (3*β/8 - θ) ≤ fullPay ν β b t θ ∧
    armTerm ν β t (-skew β - θ) ≤ fullPay ν β b t θ ∧
    armTerm ν β t ((2*π-skew β) - θ) ≤ fullPay ν β b t θ := by
  have h₁ := armTerm_nonneg ν hβ t (θ - tilt b)
  have h₂ := armTerm_nonneg ν hβ t (3*β/8 - θ)
  have h₃ := armTerm_nonneg ν hβ t (-skew β - θ)
  have h₄ := armTerm_nonneg ν hβ t ((2*π-skew β) - θ)
  unfold fullPay
  exact ⟨by linarith only [h₁,h₂,h₃,h₄],by linarith only [h₂,h₃,h₄],
    by linarith only [h₁,h₃,h₄],by linarith only [h₁,h₂,h₄],by linarith only [h₁,h₂,h₃]⟩

theorem fullPay_mass (hβ : 0 < β) (b t : ℝ) :
    Integrable (fullPay ν β b t) ∧
    (∫ θ, fullPay ν β b t θ) = 8/β * farLog ν (1/128) β t := by
  have hi := armTerm_integrable ν hβ t
  have hx : Integrable (fun θ => armTerm ν β t (θ-tilt b)) := hi.comp_sub_right _
  have hh (a : ℝ) : Integrable (fun θ => armTerm ν β t (a-θ)) :=
    (volume.measurePreserving_sub_left a).integrable_comp_of_integrable hi
  have h₁ : Integrable (fun θ => armTerm ν β t (θ-tilt b) + armTerm ν β t (3*β/8-θ)) :=
    hx.add (hh _)
  have h₂ : Integrable (fun θ => armTerm ν β t (θ-tilt b) + armTerm ν β t (3*β/8-θ) +
      armTerm ν β t (-skew β-θ)) := h₁.add (hh _)
  refine ⟨h₂.add (hh _),?_⟩
  unfold fullPay
  rw [integral_add h₂ (hh _),integral_add h₁ (hh _),integral_add hx (hh _),
    integral_sub_right_eq_self,integral_sub_left_eq_self,integral_sub_left_eq_self,
    integral_sub_left_eq_self,armTerm_mass ν hβ]
  ring

theorem skew_range (hβ : β ∈ Ioc (0:ℝ) 1) : skew β ∈ Icc (β/32) (1/32) := by
  have hr : 1 ≤ reach β :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hβ.1 hβ.2 (by norm_num : -(1/3:ℝ) ≤ 0)
  have hp := zero_lt_one.trans_le hr
  constructor
  · rw [skew,div_le_div_iff₀ (by norm_num : (0:ℝ) < 32) (by positivity)]
    have hu : β * reach β ≤ 1 := by
      unfold reach
      simpa only [rpow_neg hβ.1.le,← div_eq_mul_inv] using
        (div_le_one (rpow_pos_of_pos hβ.1 (1/3:ℝ))).mpr
          (self_le_rpow_of_le_one hβ.1.le hβ.2 (by norm_num))
    linarith only [hu]
  exact one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) hr)

theorem angle_regions (hβ : β ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc 0 (β/4))
    (hθ : θ ∈ Ioo (-π) π) :
    θ - tilt b ∈ Icc (β/128) (π-β/128) ∨
    3*β/8 - θ ∈ Icc (β/128) (π-β/128) ∨
    -skew β - θ ∈ Icc (β/128) (π-β/128) ∨
    (2*π-skew β) - θ ∈ Icc (β/128) (π-β/128) := by
  have hl := skew_range hβ
  have hx : 0 ≤ tilt b ∧ tilt b ≤ b/100 :=
    Sector.shift_range ⟨hb.1,by linarith only [hb.2,hβ.2]⟩
  rcases le_or_gt θ (-(π/2)) with ht|ht
  · right; right; left
    constructor <;> linarith only [ht,hθ.1,hl.1,hl.2,pi_gt_three,hβ.1,hβ.2]
  rcases le_or_gt θ (β/4) with hu|hu
  · right; left
    constructor <;> linarith only [ht,hu,hβ.1,hβ.2,pi_gt_three]
  rcases le_or_gt θ (π-skew β/2) with hv|hv
  · left
    constructor <;> linarith only [hu,hv,hl.1,hx.1,hx.2,hb.2,hβ.1]
  right; right; right
  constructor <;> linarith only [hv,hθ.2,hl.1,hl.2,pi_gt_three,hβ.2]

end UniqueCFT.Entropy.Sweep.Inner.Far
end
