module

public import UniqueCFT.Model.Balance
public import UniqueCFT.Entropy.Contact.Log
import Mathlib.Order.Filter.ENNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The contact envelope of one selected sequence

A single extended-real lower limit controls all finite arms at every
positive radius. Its weighted integral is bounded by the selected
straight reading. Consequently the envelope is finite almost everywhere.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Selection Selection.Loop Entropy.Sweep Filter Set Real MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ}

/-- A reading at the shifted logarithmic radius. It is defined on the
whole real line even if the raw rates have unbounded peaks. -/
def contactEnvelope (ν : CriticalState) (t : ℕ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal (straightLog (planeEntropy ν) (t n+s))) atTop

theorem contactEnvelope_measurable (ν : CriticalState) (t : ℕ → ℝ) :
    Measurable (contactEnvelope ν t) :=
  Measurable.liminf (fun _ => ((planeStripEntropy ν).measurable_straight.comp
    (measurable_const.add measurable_id)).ennreal_ofReal)

theorem contactLimit_le_envelope (ν : CriticalState) (t : ℕ → ℝ) (s : ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    contactLimit (planeEntropy ν) (fun j => exp (t j)) (fun _ => exp s) u v ≤
      ENNReal.ofReal (min u v / exp s) * contactEnvelope ν t s := by
  simpa only [log_exp, contactEnvelope] using
    (planeStripEntropy ν).contactLimit_le_log t (exp_pos s) hu hv

theorem kernel_positive (hα : 0 < α) (s : ℝ) : 0 < timeKernel α s :=
  mul_pos (half_pos hα) (exp_pos _)

/-- Fatou on the chosen sequence does not use an invariant distribution
of tangents. The mesh sequence is unchanged. -/
theorem BalancedTangent.fatou (h : BalancedTangent ν p α t μ y x) (hα : 0 < α) :
    (∫⁻ s, ENNReal.ofReal (timeKernel α s) * contactEnvelope ν t s) ≤ ENNReal.ofReal y := by
  let Y := straightLog (planeEntropy ν)
  let f := fun n s => ENNReal.ofReal (timeKernel α s * Y (t n+s))
  have hm : ∀ n, Measurable (f n) := fun n =>
    ((measurable_kernel α).mul ((planeStripEntropy ν).measurable_straight.comp
      (measurable_const.add measurable_id))).ennreal_ofReal
  have hp (s : ℝ) : ENNReal.ofReal (timeKernel α s) * contactEnvelope ν t s =
      liminf (fun n => f n s) atTop := by
    simp only [f, ENNReal.ofReal_mul (timeKernel_nonneg hα s),
      ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, Y, contactEnvelope]
  have hi (n : ℕ) : (∫⁻ s, f n s) = ENNReal.ofReal (smooth α Y (t n)) := by
    apply Eq.symm
    exact ofReal_integral_eq_lintegral_ofReal ((planeStraightSmooth ν hα).1 (t n))
      (Eventually.of_forall fun s => mul_nonneg (timeKernel_nonneg hα s)
        ((planeStripEntropy ν).straight_nonneg _))
  simp_rw [hp]
  refine (lintegral_liminf_le (u := atTop) hm).trans_eq ?_
  simp_rw [hi]
  exact (ENNReal.tendsto_ofReal h.straight).liminf_eq

theorem BalancedTangent.envelope_finite (h : BalancedTangent ν p α t μ y x) (hα : 0 < α) :
    ∀ᵐ s, contactEnvelope ν t s ≠ ⊤ := by
  have ht := (h.fatou hα).trans_lt ENNReal.ofReal_lt_top
  have hm := ((measurable_kernel α).ennreal_ofReal.mul (contactEnvelope_measurable ν t))
  filter_upwards [ae_lt_top hm ht.ne] with s hs
  intro he
  rw [Pi.mul_apply, he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (kernel_positive hα s)).ne'] at hs
  exact lt_irrefl _ hs

end UniqueCFT
end
