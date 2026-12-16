module

public import UniqueCFT.Analysis.Rigidity.Ward.ClippedMotion
public import UniqueCFT.Analysis.Rigidity.Ward.Boundary
import Mathlib.Tactic.Positivity

/-! The Ward derivative at finite outer radius. Integration by parts
eliminates the spatial derivative in the inserted variable, without
any estimate on derivatives of the kernel at infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Metric
open Profile (Config Cutoff separation)

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ ζ : Position → ℝ} {r s ε S : ℝ} {X : ℝ → Config ι} {t : ℝ}
    {D : E →L[ℝ] E} {w : E} {K : Kernel (Option ι) E V}

private theorem integrate_motion {P B A C H : Position → V} (hp : Integrable P)
    (ha : Integrable A) (hc : Integrable C) (hh : Integrable H)
    (hb : (∫ z, B z) = 0) (he : ∀ z, P z + B z = A z - C z + H z) :
    (∫ z, P z) = (∫ z, A z) - (∫ z, C z) + ∫ z, H z := by
  have h : (∫ z, A z - C z + H z) - ∫ z, P z = 0 := by
    have hu : Integrable (fun z => A z - C z + H z) := (ha.sub hc).add hh
    rw [←integral_sub hu hp,←hb]
    exact integral_congr_ae (.of_forall fun z => by dsimp only; rw [←he,add_sub_cancel_left])
  have ha' : Integrable (fun z => A z-C z) := ha.sub hc
  rw [integral_add ha' hh,
    integral_sub ha hc] at h
  exact (sub_eq_zero.mp h).symm

theorem inside_deriv (Y : Velocity) (hk : WardLaw D K) (hK : RegularKernel K)
    (hl : ∀ y ∈ (separation (Option ι)).region, Slots K y)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (he : 0 < ε) (hs : 0 < S) (hw : D w = 0)
    (hx : X t ∈ clear ι r ε) (hr : ‖X t‖+r*ε ≤ S) (hd : HasDerivAt X (Y.motion (X t)) t)
    (v : ι → E) :
    HasDerivAt (fun u => insideIntegral χ ζ ε S K w (X u) v)
      (drive Y D (insideIntegral χ ζ ε S K w) (X t) v -
        (∑ i, annulusFlux Y χ ε K w (X t) v i) +
        ∫ z, outerTerm Y χ ζ ε S K w (X t) v z) t := by
  let F := fun x => clipped χ ζ ε S K w x v
  let T := closedBall (0 : Position) (s*S)
  have ht : IsCompact T := isCompact_closedBall _ _
  have hf : ContDiffOn ℝ 1 (Function.uncurry F) (clear ι r ε ×ˢ T) :=
    fun p hp => (clipped_at hK hχ hζ he hp.1 w v S p.2).contDiffWithinAt
  have hz (z) (hz : z ∉ T) (y) : F y z = 0 := by
    have hu : s*S < ‖z‖ := lt_of_not_ge fun h => hz (mem_closedBall_zero_iff.mpr h)
    unfold F clipped
    rw [hζ.far hs hu,zero_smul]
  obtain ⟨hi,hh⟩ := integral_deriv (clear_open _ _ _) hx hd ht hf hz
  have hc : HasCompactSupport (F (X t)) :=
    HasCompactSupport.of_support_subset_isCompact ht (fun z h =>
      by by_contra h'; exact h (hz z h' (X t)))
  have hs' : ContDiff ℝ 1 (F (X t)) := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    exact (clipped_at hK hχ hζ he hx w v S z).comp z
      (show ContDiffAt ℝ 1 (fun y => (X t,y)) z by fun_prop)
  have hb := boundary_zero Y _ hs' hc
  have hg (u) : Integrable (clipped χ ζ ε S K w (X t) u) :=
    hζ.compact_weight (integrand_smooth hK hχ he hx w u).continuous hs
  obtain ⟨ha,ha'⟩ := driveAt_integral Y D (X t) (clipped χ ζ ε S K w (X t)) hg v
  have hq (i) (_ : i ∈ Finset.univ) := fluxTerm_integrable Y hK hχ he hx w v i
  have hu := outerTerm_integrable Y hK hχ hζ he hs hx w v
  apply hh.congr_deriv
  refine (integrate_motion hi ha (integrable_finsetSum _ hq) hu hb
    (clipped_motion Y hk hK hl hχ hζ he hs hw hx hr v)).trans ?_
  rw [ha',integral_finsetSum _ hq]
  rfl

end UniqueCFT.Rigidity.Ward
end
