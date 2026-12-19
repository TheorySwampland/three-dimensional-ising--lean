module

public import StressTensor.IsingIII.EvenCurrent.Weight.Basic
import UniqueCFT.Conformal.VariationSupport
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! Differentiation along a line with a fixed compactly supported
continuous density. Joint smoothness of the weight is only used near
the zero parameter. The density itself need not be differentiable. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Radial
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology

/-- Integrate a parameter derivative against a continuous density.
For all small parameters the integral is genuine, even if the weight
develops a pole away from the support. -/
theorem weighted_derivative (W : ℝ × Point 2 → ℝ)
    (hW : ∀ x, ContDiffAt ℝ 1 W (0, x)) (f : Point 2 → ℝ)
    (hc : Continuous f) (hk : HasCompactSupport f) :
    ∃ g : Point 2 → ℝ, (∀ x, HasDerivAt (fun t => W (t, x) * f x) (g x) 0) ∧
      Integrable g volume ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), Integrable (fun x => W (t, x) * f x) volume) ∧
      HasDerivAt (fun t => ∫ x, W (t, x) * f x) (∫ x, g x) 0 := by
  let D (z : ℝ × Point 2) := fderiv ℝ W z (1, 0)
  have hD (x : Point 2) : ContinuousAt D (0, x) :=
    ((hW x).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hD₀ : Continuous (fun x => D (0, x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hD x).comp (f := fun y => (0, y)) (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨L, hL⟩ := hk.exists_bound_of_continuousOn hD₀.continuousOn
  let U := {t : ℝ | ∀ x ∈ tsupport f, ContDiffAt ℝ 1 W (t, x) ∧ ‖D (t, x)‖ ≤ L + 1}
  have hU : U ∈ 𝓝 (0 : ℝ) := by
    apply eventually_on_compact_fiber hk
    intro x hx
    have hb : ‖D (0, x)‖ < L + 1 := lt_of_le_of_lt (hL x hx) (lt_add_one L)
    exact ((hW x).eventually (by simp)).and ((hD x).norm.eventually (eventually_le_nhds hb))
  let A (t : ℝ) (x : Point 2) := W (t, x) * f x
  let G (t : ℝ) (x : Point 2) := D (t, x) * f x
  have hi (t : ℝ) (ht : t ∈ U) : Integrable (A t) volume := by
    have hA : Continuous (A t) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ tsupport f
      · exact (((ht x hx).1.continuousAt.comp (f := fun y => (t, y))
          (continuous_const.prodMk continuous_id).continuousAt)).mul hc.continuousAt
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [A, hy, Pi.zero_apply, mul_zero]
    exact hA.integrable_of_hasCompactSupport (hk.mul_left (f := fun x => W (t, x)))
  have hd (x : Point 2) (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (fun u => A u x) (G t x) t := by
    by_cases hx : x ∈ tsupport f
    · have hp := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
      exact (((ht x hx).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hp).mul_const (f x)
    simp only [A, G, image_eq_zero_of_notMem_tsupport hx, mul_zero]
    exact hasDerivAt_const _ _
  have hb (x : Point 2) (t : ℝ) (ht : t ∈ U) :
      ‖G t x‖ ≤ (L + 1) * ‖f x‖ := by
    unfold G
    rw [norm_mul]
    by_cases hx : x ∈ tsupport f
    · exact mul_le_mul_of_nonneg_right (ht x hx).2 (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have h₀ : (0 : ℝ) ∈ U := mem_of_mem_nhds hU
  have hia : ∀ᶠ t in 𝓝 (0 : ℝ), Integrable (A t) volume :=
    Filter.Eventually.mono hU hi
  have ha := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := G)
    (μ := volume) (bound := fun x => (L + 1) * ‖f x‖) hU
    (hia.mono fun _ h => h.aestronglyMeasurable) (hi 0 h₀)
    (hD₀.mul hc).aestronglyMeasurable (.of_forall hb)
    ((hc.integrable_of_hasCompactSupport hk).norm.const_mul _) (.of_forall hd)
  exact ⟨G 0, fun x => hd x 0 h₀, ha.1, hia, ha.2⟩

end StressTensor.IsingIII.EvenCurrent
end
