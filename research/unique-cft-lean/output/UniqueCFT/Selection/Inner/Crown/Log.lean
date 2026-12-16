module

public import UniqueCFT.Selection.Inner.Crown.Window
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! An integral on every doubling interval with measure dr/r yields
the logarithmic window used by the reverse comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Real Filter Set MeasureTheory

theorem log_window (Y : ℝ → ℝ) (x : ℝ)
    (hi : IntegrableOn (fun r => Y r / r) (Icc (exp x) (2*exp x))) :
    IntegrableOn (fun w => Y (exp (x+w))) (Icc 0 (log 2)) ∧
    (∫ w in Icc 0 (log 2), Y (exp (x+w))) =
      ∫ r in Icc (exp x) (2*exp x), Y r / r := by
  let f := fun w => exp (x+w)
  have hc : Continuous f := continuous_exp.comp (continuous_const.add continuous_id)
  have hm : StrictMono f := fun _ _ h => exp_lt_exp.mpr (add_lt_add_right h x)
  have he : f '' Icc 0 (log 2) = Icc (exp x) (2*exp x) := by
    rw [hc.image_Icc_of_strictMono hm]
    simp only [f,exp_zero,one_mul,exp_add,exp_log (by norm_num : (0:ℝ) < 2),mul_comm (exp x)]
  have hd (w : ℝ) (_ : w ∈ Icc 0 (log 2)) : HasDerivWithinAt f (f w) (Icc 0 (log 2)) w := by
    have ht : HasDerivAt (fun t => x+t) 1 w := (hasDerivAt_id' w).const_add x
    simpa only [f,mul_one] using ht.exp.hasDerivWithinAt
  have hf : (fun w => |f w| • (Y (f w) / f w)) = fun w => Y (exp (x+w)) := by
    funext w
    rw [smul_eq_mul,abs_of_pos (show 0 < f w from exp_pos _),
      mul_div_cancel₀ _ (show f w ≠ 0 from (exp_pos _).ne')]
  rw [← he] at hi ⊢
  rw [← hf]
  exact ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd
    hm.injective.injOn (fun r => Y r/r)).mp hi,
    (integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hm.injective.injOn
      (fun r => Y r/r)).symm⟩

end UniqueCFT.Selection.Loop
end
