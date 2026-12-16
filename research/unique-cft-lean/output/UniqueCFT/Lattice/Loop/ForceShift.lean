module

public import UniqueCFT.Lattice.Loop.ForceVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the cap mass at a displaced log-radius from below, and
the unit arm there from above. Both comparisons use the same bounded
ratio of exponential kernels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion FiniteArm

variable (ν : CriticalState) (P : AngularProfile) {ε p α x : ℝ}

theorem capMass_measurable (p ε : ℝ) : Measurable (capMass ν p ε) := by
  have hm : Measurable (capWeight p ε) :=
    ((measurable_id.div_const _).pow_const _).min (measurable_const.div measurable_id)
  have hu : Measurable (Function.uncurry (fun t θ =>
      capWeight p ε θ * Inner.fullProfile (planeEntropy ν) (exp t) θ)) :=
    (hm.comp measurable_snd).mul (measurable_const.mul
      (Inner.measurable_fullCharge_params (planeStripEntropy ν)
        (measurable_exp.comp measurable_fst) measurable_snd))
  exact hu.stronglyMeasurable.integral_prod_right.measurable

theorem capMass_nonneg (p : ℝ) (he : 0 < ε) (t : ℝ) : 0 ≤ capMass ν p ε t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact mul_nonneg (capWeight.nonneg p he hθ.1) (fullProfile_nonneg ν (exp_pos _) hθ)

def radiusRatio := squareFactor P.α P.a P.b

theorem radiusRatio_pos : 0 < radiusRatio P := squareFactor_pos _ _ _

theorem radiusRatio_one : 1 ≤ radiusRatio P :=
  one_le_exp (mul_nonneg P.kernel.le ((abs_nonneg _).trans (le_max_left _ _)))

theorem abs_log_label (hx : x ∈ Ioo P.a P.b) : |x| ≤ max |P.a| |P.b| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx.1.le),
    hx.2.le.trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem capMean_shift (he : 0 < ε) (hx : x ∈ Ioo P.a P.b) (t : ℝ) :
    (radiusRatio P)⁻¹ * capMean ν P.α P.p ε t ≤ capMean ν P.α P.p ε (t+x) := by
  have ht : |(-x)| ≤ max |P.a| |P.b| := by rw [abs_neg]; exact abs_log_label P hx
  have hu := (capMass_weighted ν P.kernel P.density.pos he (t+x)).shift_le
    P.kernel (capMass_measurable ν _ _) (capMass_nonneg ν _ he) ht
  rw [add_neg_cancel_right] at hu
  rw [inv_mul_le_iff₀ (radiusRatio_pos P),capMean_eq ν P.kernel P.density.pos he,
    capMean_eq ν P.kernel P.density.pos he]
  exact hu

theorem armReading_shift (hx : x ∈ Ioo P.a P.b) (t : ℝ) :
    1 + armReading ν P.α 1 (t+x) ≤ radiusRatio P * (1 + armReading ν P.α 1 t) := by
  have hu := (latticeSecant.weighted ν P.kernel zero_lt_one t).shift_le P.kernel
    (latticeSecant.measurable ν zero_le_one) (fun s => (latticeSecant.bounds ν zero_lt_one s).1)
    (abs_log_label P hx)
  rw [mul_add,mul_one]
  exact add_le_add (radiusRatio_one P) hu

def radialError (X A : ℝ) := π/2 * ((X + 512*A) * radiusRatio P)

theorem radialError_nonneg {X A : ℝ} (hx : 0 ≤ X) (ha : 0 ≤ A) :
    0 ≤ radialError P X A :=
  mul_nonneg pi_div_two_pos.le (mul_nonneg (by positivity) (radiusRatio_pos P).le)

end UniqueCFT.Selection.Loop
end
