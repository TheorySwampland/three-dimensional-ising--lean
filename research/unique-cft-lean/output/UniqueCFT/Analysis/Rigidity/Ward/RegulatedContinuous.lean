module

public import UniqueCFT.Analysis.Rigidity.Ward.RemoteLimit
public import UniqueCFT.Analysis.Rigidity.Ward.Partial

/-! Continuity in the old marks at a fixed collision radius follows
by locally uniform removal of the outer cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Metric Filter
open Profile (Config Cutoff separation)
open scoped Topology

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Kernel (Option ι) E V}
    {χ ζ : Position → ℝ} {r s ε S : ℝ} {x : Config ι}

theorem inside_continuous (hK : RegularKernel K) (hχ : Cutoff χ r) (hζ : Cutoff ζ s)
    (he : 0 < ε) (hs : 0 < S) (hx : x ∈ clear ι r ε) (w : E) (v : ι → E) :
    ContinuousAt (fun y => insideIntegral χ ζ ε S K w y v) x := by
  let F := fun y => clipped χ ζ ε S K w y v
  let T := closedBall (0 : Position) (s*S)
  have ht : IsCompact T := isCompact_closedBall _ _
  have hf : ContDiffOn ℝ 1 (Function.uncurry F) (clear ι r ε ×ˢ T) :=
    fun p hp => (clipped_at hK hχ hζ he hp.1 w v S p.2).contDiffWithinAt
  have hz (z) (hz : z ∉ T) (y) : F y z = 0 := by
    have hu : s*S < ‖z‖ := lt_of_not_ge fun h => hz (mem_closedBall_zero_iff.mpr h)
    unfold F clipped
    rw [hζ.far hs hu,zero_smul]
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (s := T)
    ((clear_open _ _ _).mem_nhds hx) ht ht.measure_lt_top.ne (Subset.refl _) hf
  refine hd.continuousAt.congr (Eventually.of_forall fun y => ?_)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => hz z h y)

theorem regulated_continuous [CompleteSpace V] (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ r) (he : 0 < ε) (hx : x ∈ clear ι r ε) (w : E) (v : ι → E) :
    ContinuousAt (fun y => regulated χ ε K w y v) x := by
  let F := fun S y => insideIntegral χ χ ε S K w y v
  have hu : TendstoUniformlyOnFilter F (fun y => regulated χ ε K w y v) atTop (𝓝 x) := by
    have h₁ : Tendsto (@Prod.fst ℝ (Config ι)) (atTop ×ˢ 𝓝 x) atTop := tendsto_fst
    have h₂ : Tendsto (@Prod.snd ℝ (Config ι)) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    have hv := inside_limit hK ht hχ hχ he hx h₁ h₂ w v
    refine Metric.tendstoUniformlyOnFilter_iff.mpr fun a ha => ?_
    filter_upwards [Metric.tendsto_nhds.mp hv a ha] with p hp
    rw [dist_zero_right] at hp
    rw [dist_comm,dist_eq_norm]
    exact hp
  apply hu.tendsto_of_eventually_tendsto (L := fun S => F S x)
  · filter_upwards [eventually_gt_atTop 0] with S hs
    exact inside_continuous hK hχ hχ he hs hx w v
  exact hu.tendsto_at (le_of_eq_of_le (principal_singleton x) (pure_le_nhds x))

end UniqueCFT.Rigidity.Ward
end
