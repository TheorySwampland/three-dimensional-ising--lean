module

public import NonzeroQFT.RegularityHolomorphicLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Ultrafilter

/-! Parameter continuity of bounded holomorphic extensions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set
open scoped Topology

private theorem tendsto_complex_ofReal_nhds_punctured_zero :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun t ht => by
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using (mem_Ioi.mp ht).ne'

/-- A uniformly bounded family of holomorphic functions on a connected open set
depends continuously on its parameter at every point, provided its real traces
depend continuously on the parameter near zero. -/
theorem continuous_holomorphic_sections_of_real_trace {Y : Type*} [TopologicalSpace Y]
    (G : Y → ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U) (hzero : (0 : ℂ) ∈ U)
    {B : ℝ} (hB : 0 ≤ B) (hG : ∀ y, DifferentiableOn ℂ (G y) U)
    (hbound : ∀ y z, z ∈ U → ‖G y z‖ ≤ B)
    (htrace : ∀ᶠ t : ℝ in 𝓝 0, Continuous (fun y => G y (t : ℂ))) :
    ∀ z ∈ U, Continuous (fun y => G y z) := by
  intro z hz
  refine continuous_iff_ultrafilter.mpr fun y u hu => ?_
  obtain ⟨v, hv, F, hF, _, hlim⟩ := exists_holomorphic_ultrafilter_limit_of_norm_le (l := (u : Filter Y))
    hU hB hG hbound
  have hvu : v = u := Ultrafilter.eq_of_le hv
  subst v
  have hin : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ U := by
    apply (Complex.continuous_ofReal.tendsto (0 : ℝ)).eventually
    simpa only [Complex.ofReal_zero] using hU.eventually_mem hzero
  have heqreal : ∀ᶠ t : ℝ in 𝓝 0, F (t : ℂ) = G y (t : ℂ) := by
    filter_upwards [htrace, hin] with t ht htz
    exact tendsto_nhds_unique (hlim _ htz) ((ht.tendsto y).mono_left hu)
  have heqfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = G y w := by
    intro hne
    have h := (heqreal.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (tendsto_complex_ofReal_nhds_punctured_zero.eventually hne)
    obtain ⟨t, ht, htn⟩ := h.exists
    exact htn ht
  have heq := (hF.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    ((hG y).analyticOnNhd hU) hconn hzero heqfreq
  simpa only [heq hz] using hlim z hz

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
