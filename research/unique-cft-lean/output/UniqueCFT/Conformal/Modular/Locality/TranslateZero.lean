module

public import UniqueCFT.Conformal.Modular.Locality.Translation
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Two consequences of uniqueness on a strip and a half-plane.
A heated matrix element vanishing on a real ray vanishes at the
origin. The range of positive-time heat evolution is total. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open Diamond.Domain Complex Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace

variable {R : WightmanFamily 2} {d : ℝ} {ξ η : space R}

theorem heated_zero_of_ray (v : Point 2) (hp : Diamond.time + v ∈ closedFutureCone 2)
    (hm : Diamond.time - v ∈ closedFutureCone 2) (hd : 0 < d) {b : ℝ}
    (hz : ∀ s : ℝ, b < s → ⟪ξ, (timeHeat R).T d (translation R (s • v) η)⟫_ℂ = 0) :
    ⟪ξ, (timeHeat R).T d η⟫_ℂ = 0 := by
  obtain ⟨F,hF,he⟩ := heated_translation R v hp hm hd ξ η
  have ho : IsOpen {z : ℂ | |z.im| < d} := isOpen_lt continuous_im.abs continuous_const
  have hc : IsPreconnected {z : ℂ | |z.im| < d} := by
    simp only [abs_lt, ofPred_and]
    exact ((convex_halfSpace_gt Complex.imLm.isLinear (-d)).inter
      (convex_halfSpace_lt Complex.imLm.isLinear d)).isPreconnected
  have ha : EqOn F (fun _ => 0) {z : ℂ | |z.im| < d} := by
    apply (hF.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure
      analyticOnNhd_const hc (show (b : ℂ) ∈ {z : ℂ | |z.im| < d} by simpa using hd)
    apply mem_closure_of_tendsto ((continuous_ofReal.tendsto b).mono_left
      (nhdsWithin_le_nhds (s := Ioi b)))
    filter_upwards [self_mem_nhdsWithin] with s (hs : b < s)
    exact ⟨(he s).trans (hz s hs), fun h => hs.ne' (ofReal_injective h)⟩
  have hw := (he 0).symm.trans (ha (show ((0 : ℝ) : ℂ) ∈ {z : ℂ | |z.im| < d} by
    simpa using hd))
  rwa [zero_smul, translation_zero, one_apply_eq_self] at hw

theorem timeHeat_total (hd : 0 < d)
    (hz : ∀ x : space R, ⟪ξ, (timeHeat R).T d x⟫_ℂ = 0) : ξ = 0 := by
  let A := axis R Diamond.time time_future
  let F := fun z => ⟪ξ,A.act z ξ⟫_ℂ
  have hf : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} :=
    (innerSL ℂ ξ).differentiable.comp_differentiableOn (A.upper ξ).hol
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hp : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  have ha : EqOn F (fun _ => 0) {z : ℂ | 0 < z.im} := by
    apply (hf.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure
      analyticOnNhd_const hp (show vertical d ∈ {z : ℂ | 0 < z.im} by simpa using hd)
    have hv : Continuous vertical := continuous_ofReal.mul continuous_const
    apply mem_closure_of_tendsto ((hv.tendsto d).mono_left (nhdsWithin_le_nhds (s := Ioi d)))
    filter_upwards [self_mem_nhdsWithin] with s (hs : d < s)
    constructor
    · change ⟪ξ,(timeHeat R).T s ξ⟫_ℂ = 0
      have he : (timeHeat R).T s ξ = (timeHeat R).T d ((timeHeat R).T (s-d) ξ) := by
        rw [← (timeHeat R).add _ _ hd.le (sub_nonneg.mpr hs.le), add_sub_cancel]
      rw [he, hz]
    · intro h
      exact hs.ne' (by simpa using congrArg Complex.im (show vertical s = vertical d from h))
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds (x := ξ)).inner (timeHeat_tendsto R ξ)) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact ha (show vertical s ∈ {z : ℂ | 0 < z.im} by simpa using hs)

end UniqueCFT.GNS.Spectrum.Wick
end
