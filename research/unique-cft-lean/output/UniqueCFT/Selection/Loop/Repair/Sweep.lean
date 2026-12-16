module

public import UniqueCFT.Selection.Loop.Repair.Definition
public import UniqueCFT.Geometry.Repair.Area
public import UniqueCFT.Geometry.Repair.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nonnegative domination after the angular change of variables.
Only the preimage of the actual measurement window must be tested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Lower

open MeasureTheory Set Real UniqueCFT.Geometry RepairArc Entropy Sweep
open scoped ENNReal Classical

variable {N β r x s : ℝ}

private theorem integral_bound {μ : Measure ℝ} {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) :
    ENNReal.ofReal (∫ z, f z ∂μ) ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf)).le
  rw [integral_undef hi,ENNReal.ofReal_zero]
  exact bot_le

theorem sweep_bound (hr : r ∈ Icc (2:ℝ) 4) (hb : β ∈ Ioc (0:ℝ) (1/100))
    {f : ℝ → ℝ} {F : ℝ → ℝ≥0∞}
    (hp : ∀ φ ∈ Ioo 0 (2*β), sweep r β φ ∈ Ioo 0 (β/2) →
      ENNReal.ofReal |f (sweep r β φ)| ≤ F φ) :
    ENNReal.ofReal (∫ t in Ioc (0:ℝ) (β/2), |f t|) ≤ 8*∫⁻ φ in Ioo 0 (2*β), F φ := by
  let g (t : ℝ) := (Ioo 0 (β/2)).indicator (fun u => ENNReal.ofReal |f u|) t
  have hh : (∫⁻ t in Ioo 0 (β/2), ENNReal.ofReal |f t|) =
      ∫⁻ t in Ioo 0 (β/2), g t :=
    setLIntegral_congr_fun measurableSet_Ioo fun _ ht => (indicator_of_mem ht (fun u => ENNReal.ofReal |f u|)).symm
  refine (integral_bound (fun t => abs_nonneg (f t))).trans ?_
  rw [← restrict_Ioo_eq_restrict_Ioc,hh]
  have hβ : β ∈ Ioc (0:ℝ) (1/3) := ⟨hb.1,by linarith only [hb.2]⟩
  refine (sweep_lintegral hr hβ g).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  refine setLIntegral_mono' measurableSet_Ioo fun φ hφ => ?_
  unfold g
  by_cases h : sweep r β φ ∈ Ioo 0 (β/2)
  · rw [indicator_of_mem h]
    exact hp φ hφ h
  rw [indicator_of_notMem h]
  exact bot_le

theorem angle_bound {f : ℝ → ℝ} {B : ℝ≥0∞} (hf : ∀ ψ, 0 ≤ f ψ)
    (hp : ∀ ψ ∈ Icc (π/4) (π/2), ENNReal.ofReal (f ψ) ≤ B) :
    ENNReal.ofReal (Geometry.angleAverage f) ≤ B := by
  have hh : 3*angleWidth ≤ 4*angleWidth := by linarith only [angleWidth_pos]
  rw [Geometry.angleAverage,intervalIntegral.integral_of_le hh,
    ENNReal.ofReal_mul (inv_nonneg.mpr angleWidth_pos.le)]
  have he : (∫⁻ ψ in Ioc (3*angleWidth) (4*angleWidth), ENNReal.ofReal (f ψ)) ≤
      ∫⁻ _ in Ioc (3*angleWidth) (4*angleWidth), B := by
    refine setLIntegral_mono' measurableSet_Ioc fun ψ hψ => hp ψ ?_
    unfold angleWidth at hψ
    constructor <;> linarith only [hψ.1,hψ.2,pi_pos]
  refine (mul_le_mul_of_nonneg_left ((integral_bound hf).trans he) bot_le).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioc,show 4*angleWidth-3*angleWidth = angleWidth by ring,
    ENNReal.ofReal_inv_of_pos angleWidth_pos,mul_left_comm,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr angleWidth_pos).ne' ENNReal.ofReal_ne_top,
    mul_one]

theorem coefficient (h : (x,s) ∈ window) (hb : 0 < β) (N : ℝ) (F : ℝ≥0∞) :
    ENNReal.ofReal (x-2*s+s) * (ENNReal.ofReal (β/2)*(ENNReal.ofReal (N^2*s)*(8*F))) ≤
      16 / ENNReal.ofReal β * (ENNReal.ofReal (N^2*β^2)*F) := by
  have hu := radii h
  have hs : 0 < s := by linarith only [hu.2.1]
  have hR : 0 < x-2*s+s := by linarith only [hu.1.1,hs]
  have hx : x ≤ 25/8 := h.1.2
  have ht : (x-2*s+s)*s ≤ 4 := (mul_le_mul
    (show x-2*s+s ≤ 3 by linarith only [hx,hu.2.1])
    (show s ≤ 4/3 by linarith only [hu.2.2]) hs.le (by norm_num)).trans (by norm_num)
  have he : (x-2*s+s)*(β/2)*(N^2*s)*8 ≤ 16*β⁻¹*(N^2*β^2) := by
    rw [show 16*β⁻¹*(N^2*β^2) = 16*(N^2*β) by field_simp]
    linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg N) hb.le)]
  calc
    _ = ENNReal.ofReal ((x-2*s+s)*(β/2)*(N^2*s)*8)*F := by
      conv_rhs => rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hR.le,show ENNReal.ofReal 8 = 8 by norm_num]
      simp only [mul_assoc]
    _ ≤ ENNReal.ofReal (16*β⁻¹*(N^2*β^2))*F :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal he) bot_le
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),
        ENNReal.ofReal_inv_of_pos hb,show ENNReal.ofReal 16 = 16 by norm_num,div_eq_mul_inv,mul_assoc]

end UniqueCFT.Selection.Loop.Lower
end
