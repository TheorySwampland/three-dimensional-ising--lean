module

public import UniqueCFT.Selection.PotentialSector
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For each sector the angle is translated by a constant. The sine
factor divided by the angle decreases, so the only loss comes from
the length of the interval of possible sector edges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Sector

open MeasureTheory Real Set

def growth (θ : ℝ) := θ ^ (1 / 12 : ℝ)

def shift (b : ℝ) := b * growth b / 100

def core (T b : ℝ) := Ioc b (min (2*b) T)

variable {b T θ φ : ℝ}

theorem growth_measurable : Measurable growth := measurable_id.pow_const _

theorem shift_measurable : Measurable shift := (measurable_id.mul growth_measurable).div_const _

theorem growth_nonneg (h : 0 ≤ θ) : 0 ≤ growth θ := rpow_nonneg h _

theorem growth_le_one (h : θ ∈ Ioc 0 1) : growth θ ≤ 1 :=
  rpow_le_one h.1.le h.2 (by norm_num)

theorem shift_range (h : b ∈ Ioc 0 1) : 0 ≤ shift b ∧ shift b ≤ b/100 := by
  have hn := growth_nonneg h.1.le
  exact ⟨div_nonneg (mul_nonneg h.1.le hn) (by norm_num),
    div_le_div_of_nonneg_right (mul_le_of_le_one_right h.1.le (growth_le_one h)) (by norm_num)⟩

theorem core_shift (hT : T ≤ 1) (hb : 0 < b) (hθ : θ ∈ core T b) :
    θ - shift b ∈ Ioc 0 θ ∧ b ∈ edges growth (θ - shift b) := by
  obtain ⟨ht,hc⟩ := le_min_iff.mp hθ.2
  obtain ⟨hl,hu⟩ := shift_range ⟨hb,hθ.1.le.trans (hc.trans hT)⟩
  let φ := θ - shift b
  have hp : 0 < φ := by unfold φ; linarith only [hθ.1,hb,hu]
  have he : b ≤ 2 * φ := by unfold φ; linarith only [hθ.1,hb,hu]
  have hg : growth b ≤ 2 * growth φ := by
    unfold growth
    refine (rpow_le_rpow hb.le he (by norm_num : (0 : ℝ) ≤ 1/12)).trans ?_
    rw [mul_rpow two_pos.le hp.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (rpow_nonneg hp.le _)
  have hw := mul_le_mul he hg (growth_nonneg hb.le) (mul_nonneg two_pos.le hp.le)
  have hs : shift b ≤ φ * growth φ / 2 := by
    unfold shift
    linarith only [hw,mul_nonneg hp.le (growth_nonneg hp.le)]
  exact ⟨⟨hp,sub_le_self _ hl⟩,by linarith only [ht,hl],
    hθ.1.trans_le (by dsimp only [φ] at hs; linarith only [hs])⟩

theorem sinc_le (hf : φ ∈ Ioc 0 θ) (ht : θ ≤ π) : sin θ / θ ≤ sin φ / φ := by
  have hθ := hf.1.trans_le hf.2
  have hk := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show θ ∈ Icc 0 π from ⟨hθ.le,ht⟩) (sub_nonneg.mpr ((div_le_one hθ).mpr hf.2))
    (div_pos hf.1 hθ).le (sub_add_cancel 1 (φ / θ))
  simp only [smul_eq_mul, mul_zero, sin_zero, zero_add, div_mul_cancel₀ _ hθ.ne'] at hk
  rw [div_le_div_iff₀ hθ hf.1]
  exact (mul_comm _ _).le.trans (by
    rw [div_mul_eq_mul_div,div_le_iff₀ hθ] at hk
    exact hk)

/-- Pointwise transport on the open-left sector. A and D include
the area factor, while F includes both area and sine. -/
theorem split (hT : T ≤ 1) (hb : 0 < b) (hθ : θ ∈ core T b)
    {A D : ℝ} {F : ℝ → ℝ} (hd : 0 ≤ D)
    (hf : sin (θ - shift b) * D ≤ F (θ - shift b)) :
    2 / θ * (sin θ * A) ≤ 2 / b * (θ * max 0 (A-D)) + reading growth F b (θ-shift b) := by
  obtain ⟨hφ,hb'⟩ := core_shift hT hb hθ
  have ht := hb.trans hθ.1
  have hp := (le_min_iff.mp hθ.2).2.trans (hT.trans (by linarith only [pi_gt_three] : 1 ≤ π))
  have h₀ := sin_nonneg_of_nonneg_of_le_pi ht.le hp
  have h₁ : sin θ / θ ≤ θ / b :=
    ((div_le_one ht).mpr (sin_le ht.le)).trans ((one_le_div hb).mpr hθ.1.le)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (le_max_left (0 : ℝ) (A-D))
  have h₃ := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (A-D)) (div_nonneg h₀ ht.le)
  have h₄ := mul_le_mul_of_nonneg_right (sinc_le hφ hp) hd
  have h₅ := mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hφ.1.le)
  rw [reading,ite_eq_left hb']
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ h₅ ⊢
  linarith only [h₂,h₃,h₄,h₅]

end UniqueCFT.Selection.Sector
end
