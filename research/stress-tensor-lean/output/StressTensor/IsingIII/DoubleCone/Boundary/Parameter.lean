module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Differentiation of a complex-valued integral over configurations.
A common compact support turns pointwise joint regularity into a uniform
bound on the parameter derivative in a neighborhood of the fixed time. -/

@[expose] public section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {n : ℕ} {F : ℝ → Config 2 n → ℂ} {K : Set (Config 2 n)} {t : ℝ}

private theorem smooth_off (hk : IsCompact K) (hs : ∀ u x, x ∉ K → F u x = 0)
    (u : ℝ) {x : Config 2 n} (hx : x ∉ K) :
    ContDiffAt ℝ 1 (Function.uncurry F) (u, x) := by
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  have he : ∀ᶠ p : ℝ × Config 2 n in 𝓝 (u, x), p.2 ∉ K :=
    continuous_snd.continuousAt (hk.isClosed.isOpen_compl.mem_nhds hx)
  filter_upwards [he] with p hp
  exact hs p.1 p.2 hp

/-- Local integrability of the family and integrability of the derivative
are both consequences of the same compact-support hypotheses. -/
theorem parameter_integral_control (hk : IsCompact K) (hs : ∀ u x, x ∉ K → F u x = 0)
    (hd : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (t, x)) :
    (∀ᶠ u in 𝓝 t, Integrable (F u) volume) ∧
    Integrable (fun x => deriv (fun u => F u x) t) volume ∧
    HasDerivAt (fun u => ∫ x, F u x) (∫ x, deriv (fun u => F u x) t) t := by
  let D (z : ℝ × Config 2 n) := fderiv ℝ (Function.uncurry F) z (1, 0)
  have ht (x : Config 2 n) : ContDiffAt ℝ 1 (Function.uncurry F) (t, x) := by
    by_cases hx : x ∈ K
    · exact hd x hx
    exact smooth_off hk hs t hx
  have hD (x : Config 2 n) : ContinuousAt D (t, x) :=
    ((ht x).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hD₀ : Continuous (fun x => D (t, x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hD x).comp (f := fun y => (t, y)) (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨L, hL⟩ := hk.exists_bound_of_continuousOn hD₀.continuousOn
  let U := {u : ℝ | ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (u, x) ∧ ‖D (u, x)‖ ≤ L + 1}
  have hU : U ∈ 𝓝 t := by
    refine hk.eventually_forall_of_forall_eventually fun x hx => ?_
    have hb : ‖D (t, x)‖ < L + 1 := (hL x hx).trans_lt (lt_add_one _)
    exact ((ht x).eventually (by simp)).and ((hD x).norm.eventually (eventually_le_nhds hb))
  have hreg (u : ℝ) (hu : u ∈ U) (x : Config 2 n) :
      ContDiffAt ℝ 1 (Function.uncurry F) (u, x) := by
    by_cases hx : x ∈ K
    · exact (hu x hx).1
    exact smooth_off hk hs u hx
  have hi (u : ℝ) (hu : u ∈ U) : Integrable (F u) volume := by
    have hF : Continuous (F u) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hreg u hu x).continuousAt.comp (f := fun y => (u, y))
          (continuous_const.prodMk continuous_id).continuousAt
    exact hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hk fun x h => by_contra fun hx => h (hs u x hx))
  let G (u : ℝ) (x : Config 2 n) := D (u, x)
  have hder (x : Config 2 n) (u : ℝ) (hu : u ∈ U) :
      HasDerivAt (fun v => F v x) (G u x) u :=
    HasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (v, x)) (l := Function.uncurry F)
      (l' := fderiv ℝ (Function.uncurry F) (u, x)) u
      ((hreg u hu x).differentiableAt one_ne_zero).hasFDerivAt
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u x))
  let bound := K.indicator (fun _ => L + 1)
  have hbound (x : Config 2 n) (u : ℝ) (hu : u ∈ U) : ‖G u x‖ ≤ bound x := by
    by_cases hx : x ∈ K
    · rw [show bound x = L + 1 from Set.indicator_of_mem hx _]
      exact (hu x hx).2
    rw [← (hder x u hu).deriv, show bound x = 0 from Set.indicator_of_notMem hx _]
    rw [show (fun v => F v x) = fun _ => 0 from funext fun v => hs v x hx, deriv_const', norm_zero]
  have hb : Integrable bound volume :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have htU : t ∈ U := mem_of_mem_nhds hU
  have hia : ∀ᶠ u in 𝓝 t, Integrable (F u) volume := Eventually.mono hU hi
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := bound) (μ := volume) hU
    (hia.mono fun _ h => h.aestronglyMeasurable) (hi t htU) hD₀.aestronglyMeasurable
    (Eventually.of_forall hbound) hb (Eventually.of_forall hder)
  have he (x : Config 2 n) : deriv (fun u => F u x) t = G t x := (hder x t htU).deriv
  simp only [he]
  exact ⟨hia, hparam⟩

theorem parameter_integral_on (hk : IsCompact K) (hs : ∀ u x, x ∉ K → F u x = 0)
    (hd : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) (t, x)) :
    HasDerivAt (fun u => ∫ x, F u x) (∫ x, deriv (fun u => F u x) t) t :=
  (parameter_integral_control hk hs hd).2.2

theorem parameter_integral (hk : IsCompact K) (hs : ∀ u x, x ∉ K → F u x = 0)
    (hd : ∀ x, ContDiffAt ℝ 1 (Function.uncurry F) (t, x)) :
    HasDerivAt (fun u => ∫ x, F u x) (∫ x, deriv (fun u => F u x) t) t :=
  parameter_integral_on hk hs fun x _ => hd x

end StressTensor.IsingIII.DoubleCone.Boundary
