module

public import UniqueCFT.Entropy.Cocycle.Density
public import UniqueCFT.Entropy.Cocycle.Plancherel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first two derivatives of a translated resolvent difference are
integrable. Hence its Fourier transform is also integrable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open MeasureTheory FourierTransform Filter
open Real (sigmoid hasDerivAt_sigmoid sigmoid_le_one sigmoid_nonneg)

/-- Real resolvent displacement regarded as a complex test. -/
def test (a u : ℝ) := (shift a u : ℂ)

theorem test_contDiff (a : ℝ) : ContDiff ℝ 2 (test a) := by
  have h := contDiff_sigmoid.comp (contDiff_id.sub (contDiff_const (c := a)))
  exact (Complex.ofRealCLM.contDiff.comp (h.sub contDiff_sigmoid)).of_le le_top

theorem test_integrable (a : ℝ) : Integrable (test a) := (shift_integrable a).ofReal

theorem test_deriv (a : ℝ) :
    deriv (test a) = fun u => (density (u - a) : ℂ) - density u := by
  funext u
  have h : HasDerivAt (shift a) (density (u - a) - density u) u := by
    simpa only [density, mul_one] using!
      ((hasDerivAt_sigmoid (u - a)).comp u ((hasDerivAt_id' u).sub_const a)).sub
        (hasDerivAt_sigmoid u)
  rw [← Complex.ofReal_sub]
  exact h.ofReal_comp.deriv

theorem deriv_test_integrable (a : ℝ) : Integrable (deriv (test a)) := by
  rw [test_deriv]
  have hi : Integrable (fun u => (density u : ℂ)) := density_integrable.ofReal
  exact (hi.comp_sub_right a).sub hi

private theorem density_deriv (u : ℝ) :
    HasDerivAt density (density u * (1 - 2 * sigmoid u)) u := by
  have h := (hasDerivAt_sigmoid u).mul ((hasDerivAt_sigmoid u).const_sub 1)
  convert! h using 1
  unfold density
  ring

private theorem density_deriv_integrable :
    Integrable (fun u => density u * (1 - 2 * sigmoid u)) := by
  refine density_integrable.mono' (by
    have hc : Continuous density :=
      continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)
    have hc' : Continuous (fun u => density u * (1 - 2 * sigmoid u)) := by fun_prop
    exact hc'.aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Real.norm_of_nonneg (density_pos _).le, Real.norm_eq_abs]
  apply mul_le_of_le_one_right (density_pos _).le
  rw [abs_le]
  constructor <;> linarith [sigmoid_nonneg u, sigmoid_le_one u]

theorem second_test_integrable (a : ℝ) : Integrable (deriv (deriv (test a))) := by
  let g (u : ℝ) := density u * (1 - 2 * sigmoid u)
  have h : deriv (deriv (test a)) = fun u => (g (u - a) : ℂ) - g u := by
    rw [test_deriv]
    funext u
    have hd : HasDerivAt (fun x => density (x - a) - density x) (g (u - a) - g u) u := by
      simpa only [mul_one, g] using!
        ((density_deriv (u - a)).comp u ((hasDerivAt_id' u).sub_const a)).sub (density_deriv u)
    simpa only [Complex.ofReal_sub] using hd.ofReal_comp.deriv
  rw [h]
  have hi : Integrable (fun u => (g u : ℂ)) := density_deriv_integrable.ofReal
  exact (hi.comp_sub_right a).sub hi

theorem fourier_test_integrable (a : ℝ) : Integrable (𝓕 (test a)) := by
  apply transform_integrable (test_contDiff a)
  intro n hn
  interval_cases n
  · simpa using test_integrable a
  · simpa only [iteratedDeriv_one] using deriv_test_integrable a
  · rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact second_test_integrable a

end UniqueCFT.Entropy.Cocycle
end
