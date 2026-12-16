module

public import UniqueCFT.Entropy.Inner.Radial.Derivative
public import UniqueCFT.Entropy.Inner.Radial.Shell
public import UniqueCFT.Entropy.Inner.Radial.Integral
public import UniqueCFT.Entropy.Repair.Bracket
public import UniqueCFT.Entropy.Loop.Rate
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a differentiability point the pressure of the fixed reference
window bounds both directions of motion. Adding the integral of that
pressure gives a local maximum, and its derivative recovers the signed
first variation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Real Set Geometry.Polygon MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M q r u t : ℝ} {n : ℕ}

section

variable (h : StripEntropy S M) (hn : 2 ≤ n)

include h hn

theorem radial_supporting_integral (hr : 0 < r) (hrq : r ≤ q) (hu : 0 < u) (huq : u ≤ q) :
    average S (rounded n (side n q u) u) + 2 * n * (∫ v in r..u, arcDensity S n q r v) ≤
      average S (rounded n (side n q r) r) := by
  rw [← average_centered h.translate, ← average_centered h.translate]
  have he := funext (rootCost_eq_pressure h.submod h.site (window_centered n q r))
  rcases le_total r u with hru | hur
  · have hc := (Repair.nested h.submod h.translate h.site (window_centered n q u)
      (window_centered n q r) (centered_antitone hn hr hru huq)).1
    rw [← he, shell_integral h hn hr hru huq] at hc
    rw [add_comm]
    exact le_sub_iff_add_le.mp hc
  · have hc := (Repair.nested h.submod h.translate h.site (window_centered n q r)
      (window_centered n q u) (centered_antitone hn hu hur hrq)).2
    rw [← he, shell_integral h hn hu hur hrq] at hc
    rw [intervalIntegral.integral_symm, mul_neg, ← sub_eq_add_neg]
    exact sub_le_comm.mp hc

theorem radial_cost_derivative (ht : exp t < q)
    (hd : DifferentiableAt ℝ (fun x => polygonCost S n q (exp x)) t) :
    deriv (fun x => polygonCost S n q (exp x)) t =
      (sideFactor n - π) * exp t * stripCeiling S -
        2 * n * (arcDensity S n q (exp t) (exp t) * exp t) := by
  let F (x : ℝ) := polygonCost S n q (exp x) +
    ((n:ℝ) * side n q (exp x) + π * exp x) * stripCeiling S +
      2 * n * (∫ v in exp t..exp x, arcDensity S n q (exp t) v)
  have hm : IsLocalMax F t := by
    filter_upwards [continuous_exp.continuousAt.eventually (gt_mem_nhds ht)] with x hx
    change F x ≤ F t
    simp only [F, polygonCost, sub_add_cancel, intervalIntegral.integral_same, mul_zero, add_zero]
    exact radial_supporting_integral h hn (exp_pos _) ht.le (exp_pos _) (le_of_lt hx)
  have hp := (((((hasDerivAt_exp t).const_sub q).const_mul (2 * tan (turn n / 2))).const_mul
    (n:ℝ)).add ((hasDerivAt_exp t).const_mul π)).mul_const (stripCeiling S)
  have hI := (arcDensity_deriv h hn ht).const_mul (2 * (n:ℝ))
  have he := hm.hasDerivAt_eq_zero ((hd.hasDerivAt.add hp).add hI)
  unfold sideFactor
  linarith only [he]

theorem radial_signed_variation (ht : exp t < q)
    (hd : DifferentiableAt ℝ (fun x => polygonCost S n q (exp x)) t) :
    deriv (fun x => polygonCost S n q (exp x)) t =
      2 * n * (exp t)^2 *
        (∫ θ in Ioo 0 (turn n), radialWeight n θ * (rootMean S (exp t) -
          rootCost S (rounded n (side n q (exp t)) (exp t)) (capPoint (exp t) 0 θ))) -
      (sideFactor n - π) * (straightLog S t - pairLog S t) := by
  have hw : IntegrableOn (radialWeight n) (Ioo 0 (turn n)) :=
    ((continuous_radialWeight n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hi := integrable_radialWeight n (integrable_root_arc h.site
    (open_rounded n (side n q (exp t)) (exp t)).measurableSet (exp t) (turn n))
  rw [radial_cost_derivative h hn ht hd, arcDensity_self]
  simp_rw [mul_sub (radialWeight n _) (rootMean S _)]
  rw [integral_sub (hw.mul_const _) hi, integral_mul_const]
  unfold straightLog pairLog contactRate stripGap
  linarith only [congrArg (fun x => 2 * (exp t)^2 * rootMean S (exp t) * x)
    (radialWeight_mass hn)]

end

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
