module

public import UniqueCFT.Analysis.Rigidity.Ward.Clear
public import UniqueCFT.Analysis.Rigidity.Profile.Outer
import Mathlib.Tactic.Positivity

/-! The moving inner fluxes are compactly supported and remain
unchanged by a sufficiently distant outer cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Filter
open Profile (Config place extend exterior Cutoff separation)
open scoped Topology

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ ζ : Position → ℝ} {r s ε S : ℝ} {x : Config ι} {z : Position}
    {K : Kernel (Option ι) E V}

theorem fluxTerm_zero (Y : Velocity) (hχ : Cutoff χ r) (he : 0 < ε) (hx : x ∈ clear ι r ε)
    (K : Kernel (Option ι) E V) (w : E) (v : ι → E) (i : ι) (z : Position)
    (hz : ¬(ε ≤ (separation (Option ι)).val (extend x z) ∧ ‖z‖ ≤ ‖x‖+r*ε)) :
    fluxTerm Y χ ε K w x v i z = 0 := by
  have hn : fderiv ℝ χ (ε⁻¹ • (z-place x i)) = 0 :=
    not_ne_iff.mp fun ht => hz (gap_of_normal hχ he hx i ht)
  rw [fluxTerm,hn,zero_apply,zero_smul]

theorem fluxTerm_integrable (Y : Velocity) (hK : RegularKernel K) (hχ : Cutoff χ r)
    (he : 0 < ε) (hx : x ∈ clear ι r ε) (w : E) (v : ι → E) (i : ι) :
    Integrable (fluxTerm Y χ ε K w x v i) := by
  have hf : Continuous (fluxTerm Y χ ε K w x v i) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let δ := separation (Option ι)
    by_cases hz : ε ≤ δ.val (extend x z)
    · have hu : extend x z ∈ δ.region := he.trans_le hz
      have ha := (hK (extendSlots v w)).continuousOn.continuousAt (δ.region_open.mem_nhds hu)
      have hb := (hχ.smooth.continuous_fderiv (by simp)).comp
        (show Continuous (fun y => ε⁻¹ • (y-place x i)) by fun_prop)
      have hc := hb.clm_apply (show Continuous (fun y => ε⁻¹ • (Y.field y-Y.field (place x i)))
        by have := Y.field_continuous; fun_prop)
      exact hc.continuousAt.smul (ha.comp (Profile.continuous_extend x).continuousAt)
    refine (continuousAt_const (y := (0:V))).congr ?_
    have hc := δ.continuous.comp (Profile.continuous_extend x)
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hz))] with y hy
    exact (fluxTerm_zero Y hχ he hx K w v i y (fun h => (not_le_of_gt hy) h.1)).symm
  refine hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (‖x‖+r*ε)) ?_)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hz (fluxTerm_zero Y hχ he hx K w v i z (fun hv => h.not_ge hv.2))

theorem fluxTerm_clip (Y : Velocity) (hχ : Cutoff χ r) (hζ : Cutoff ζ s)
    (he : 0 < ε) (hs : 0 < S) (hx : x ∈ clear ι r ε) (hr : ‖x‖+r*ε ≤ S)
    (K : Kernel (Option ι) E V) (w : E) (v : ι → E) (i : ι) (z : Position) :
    ζ (S⁻¹ • z) • fluxTerm Y χ ε K w x v i z = fluxTerm Y χ ε K w x v i z := by
  by_cases hz : ‖z‖ ≤ S
  · rw [hζ.near hs hz,one_smul]
  rw [fluxTerm_zero Y hχ he hx K w v i z (fun hv => hz (hv.2.trans hr)),smul_zero]

theorem outerTerm_integrable (Y : Velocity) (hK : RegularKernel K)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s)
    (he : 0 < ε) (hs : 0 < S) (hx : x ∈ clear ι r ε) (w : E) (v : ι → E) :
    Integrable (outerTerm Y χ ζ ε S K w x v) := by
  have hh := (hζ.smooth.continuous_fderiv (by simp)).comp
    (show Continuous (fun z : Position => S⁻¹ • z) by fun_prop)
  have ha := hh.clm_apply (show Continuous (fun z => S⁻¹ • Y.field z)
    by have := Y.field_continuous; fun_prop)
  have hc : Continuous (outerTerm Y χ ζ ε S K w x v) :=
    ha.smul (integrand_smooth hK hχ he hx w v).continuous
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (s*S)) ?_)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  refine le_of_not_gt fun h => hz ?_
  have hu : s < ‖S⁻¹ • z‖ := by
    rwa [norm_smul_of_nonneg (by positivity),lt_inv_mul_iff₀ hs,mul_comm S]
  rw [outerTerm,hζ.normal_outside hu,zero_apply,zero_smul]

end UniqueCFT.Rigidity.Ward
end
