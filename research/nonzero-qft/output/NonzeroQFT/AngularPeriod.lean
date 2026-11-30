module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.Constructions

/-! Extension of real angular periods to entire functions. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set
open scoped Topology

/-- A real period of the restriction of an entire function is a period on `ℂ`. -/
theorem periodic_of_real_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {p : ℝ} (hf : AnalyticOnNhd ℂ f univ)
    (hp : Function.Periodic (fun x : ℝ => f (x : ℂ)) p) :
    Function.Periodic f (p : ℂ) := by
  have htranslated : AnalyticOnNhd ℂ (fun z => f (z + (p : ℂ))) univ := by
    intro z _
    exact AnalyticAt.fun_comp (hf (z + (p : ℂ)) (mem_univ _))
      (analyticAt_id.add analyticAt_const)
  have hreal : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx => by simpa using hx
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f (z + (p : ℂ)) = f z :=
    hreal.frequently (Frequently.of_forall fun x => by simpa only [Complex.ofReal_add] using hp x)
  exact congrFun (htranslated.eq_of_frequently_eq hf hfreq)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
