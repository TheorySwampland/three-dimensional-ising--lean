module

public import UniqueCFT.Lattice.Report.Null.Gauge
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! Realize the space of localized readings as a closed subspace of
a countable product of sup-norm spaces. The closed linear identities
are exactly the pointwise formulas for the probes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter Topology
open scoped Classical Topology ENNReal

variable {Y : Type}

abbrev BoxSpace (Y : Type) := lp (fun _ : Probe Y => ℝ) ∞

def profile (f : ↥(localized Y)) (p : ℕ) : BoxSpace Y :=
  ⟨fun z => z.weight^p * z.read f.val,memℓp_infty ⟨gauge p f,Set.forall_mem_range.mpr
    fun z => by rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos z.positive p)]
                exact gauge_bound p f z⟩⟩

theorem profile_apply (f : ↥(localized Y)) (p : ℕ) (z : Probe Y) :
    profile f p z = z.weight^p * z.read f.val := rfl

theorem profile_norm (f : ↥(localized Y)) (p : ℕ) : ‖profile f p‖ = gauge p f := by
  refine le_antisymm (lp.norm_le_of_forall_le (apply_nonneg _ _) fun z => ?_)
    (gauge_le _ _ (norm_nonneg _) fun z => ?_)
  · rw [Real.norm_eq_abs,profile_apply,abs_mul,abs_of_pos (pow_pos z.positive p)]
    exact gauge_bound p f z
  have he := lp.norm_apply_le_norm ENNReal.top_ne_zero (profile f p) z
  rwa [Real.norm_eq_abs,profile_apply,abs_mul,abs_of_pos (pow_pos z.positive p)] at he

theorem profile_dist (f g : ↥(localized Y)) (p : ℕ) :
    dist (profile f p) (profile g p) = gauge p (f-g) := by
  rw [dist_eq_norm,←profile_norm]
  refine congrArg norm (lp.ext <| funext fun z => ?_)
  change profile f p z - profile g p z = profile (f-g) p z
  rw [profile_apply,profile_apply,profile_apply,Submodule.coe_sub,map_sub,mul_sub]

theorem profile_injective : Function.Injective (profile (Y := Y)) := by
  intro f g h
  refine Subtype.ext (funext fun x => ?_)
  have hh := congrArg (fun u : ℕ → BoxSpace Y => u 0 (.point x)) h
  simpa only [profile_apply,pow_zero,one_mul,Probe.point_apply] using hh

private def extract (u : ℕ → BoxSpace Y) (x : Site → Y) := u 0 (.point x)

theorem profile_closed : IsClosed (Set.range (profile (Y := Y))) := by
  let D := fun p (z : Probe Y) => {u : ℕ → BoxSpace Y |
    u p z = z.weight^p * z.read (extract u)}
  have he : Set.range (profile (Y := Y)) = ⋂ p, ⋂ z, D p z := by
    ext u
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨f,rfl⟩ p
      have hh : extract (profile f) = f.val := funext fun x => by
        simp only [extract,profile_apply,pow_zero,one_mul,Probe.point_apply]
      exact Set.mem_iInter.mpr fun z => by simp [D,hh,profile_apply]
    intro hu
    have hh (p) (z) : u p z = z.weight^p * z.read (extract u) := Set.mem_iInter.mp (hu p) z
    have hs : extract u ∈ localized Y := by
      intro p
      refine ⟨‖u p‖,norm_nonneg _,fun z => ?_⟩
      have hb := lp.norm_apply_le_norm ENNReal.top_ne_zero (u p) z
      rwa [Real.norm_eq_abs,hh,abs_mul,abs_of_pos (pow_pos z.positive p)] at hb
    exact ⟨⟨extract u,hs⟩,funext fun p => lp.ext <| funext fun z => (hh p z).symm⟩
  rw [he]
  have hc (p : ℕ) (z : Probe Y) : Continuous (fun u : ℕ → BoxSpace Y => u p z) :=
    (lp.evalCLM ℝ _ ∞ z).continuous.comp (continuous_apply p)
  refine isClosed_iInter fun p => isClosed_iInter fun z => isClosed_eq (hc p z)
    (continuous_const.mul ?_)
  cases z with
  | point x => exact hc 0 (.point x)
  | variation _ x y _ => exact (hc 0 (.point x)).sub (hc 0 (.point y))

theorem profile_embedding (Y : Type) :
    let _ := localTopology Y
    IsClosedEmbedding (profile (Y := Y)) := by
  intro
  refine ⟨⟨isInducing_iff_nhds.mpr fun x => ?_,profile_injective⟩,profile_closed⟩
  have ht (F : Filter ↥(localized Y)) :
      F ≤ 𝓝 x ↔ F ≤ comap profile (𝓝 (profile x)) := by
    rw [←tendsto_iff_comap,←tendsto_id',tendsto_pi_nhds,
      (local_withSeminorms Y).tendsto_nhds]
    simp only [Metric.tendsto_nhds,profile_dist,id_eq]
  exact le_antisymm ((ht _).mp le_rfl) ((ht _).mpr le_rfl)

end UniqueCFT.Report.Null
end
