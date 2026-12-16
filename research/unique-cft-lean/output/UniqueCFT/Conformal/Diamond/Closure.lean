module

public import UniqueCFT.Conformal.Diamond.Modular
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The graph of the strong orbit derivative is closed and stable
under integrable superposition. These statements concern a single
modular generator, so no closedness of a difference of unbounded
operators is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.ModularAction

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One-parameter group property of the modular action. -/
def GroupLaw (M : ModularAction E) : Prop :=
  ∀ s t : ℝ, ∀ ξ : E, M.V (s+t) ξ = M.V s (M.V t ξ)

theorem norm_action (M : ModularAction E) (t : ℝ) (ξ : E) : ‖M.V t ξ‖ = ‖ξ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), M.isometry, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

variable {M : ModularAction E}

theorem GroupLaw.orbit_derivative (hg : M.GroupLaw) {ξ η : E}
    (hd : HasDerivAt (fun t => M.V t ξ) η 0) (s : ℝ) :
    HasDerivAt (fun t => M.V t ξ) (M.V s η) s := by
  have h := (M.V s).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [hg s, Function.comp_apply, zero_add, M.at_zero] using h.tendsto_slope_zero

/-- Uniform convergence of derivatives follows from isometry. -/
theorem GroupLaw.closed (hg : M.GroupLaw) {ι : Type*} {l : Filter ι} [l.NeBot]
    {x y : ι → E} {ξ η : E} (hx : Tendsto x l (𝓝 ξ)) (hy : Tendsto y l (𝓝 η))
    (hd : ∀ᶠ i in l, HasDerivAt (fun t => M.V t (x i)) (y i) 0) :
    HasDerivAt (fun t => M.V t ξ) η 0 := by
  have ht : TendstoUniformly (fun i t => M.V t (y i)) (fun t => M.V t η) l := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with i hi
    intro t
    rw [dist_eq_norm, ← map_sub, norm_action, ← dist_eq_norm, dist_comm]
    exact hi
  have hs := hasDerivAt_of_tendstoUniformly (f := fun i t => M.V t (x i))
    (g := fun t => M.V t ξ) ht (hd.mono fun _ hi => hg.orbit_derivative hi)
    (fun t => ((M.V t).continuous.tendsto ξ).comp hx) 0
  rwa [M.at_zero] at hs

variable [CompleteSpace E]

/-- Integrating the graph of an orbit derivative commutes with taking
that derivative. Both vector components are Bochner integrable. -/
theorem GroupLaw.integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hg : M.GroupLaw) {x y : Ω → E} (hx : Integrable x μ) (hy : Integrable y μ)
    (hd : ∀ᵐ i ∂μ, HasDerivAt (fun t => M.V t (x i)) (y i) 0) :
    HasDerivAt (fun t => M.V t (∫ i, x i ∂μ)) (∫ i, y i ∂μ) 0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t i => M.V t (x i)) (F' := fun t i => M.V t (y i))
    (x₀ := (0 : ℝ)) (s := Set.univ) (μ := μ) (bound := fun i => ‖y i‖) univ_mem
    (Eventually.of_forall fun t => ((M.V t).integrable_comp hx).aestronglyMeasurable)
    ((M.V 0).integrable_comp hx) ((M.V 0).integrable_comp hy).aestronglyMeasurable
    (Eventually.of_forall fun i t _ => (M.norm_action t (y i)).le) hy.norm
    (hd.mono fun _ hi t _ => hg.orbit_derivative hi t)
  simpa only [M.at_zero, ← ContinuousLinearMap.integral_comp_comm _ hx] using h.2

end UniqueCFT.Diamond.ModularAction
end
