module

public import UniqueCFT.Analysis.Rigidity.Ward.RemoteLimit
public import UniqueCFT.Analysis.Rigidity.Ward.InsideDeriv
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Abel

/-! The genuine derivative of the once-regulated integral along
a Ward trajectory. Locally uniform convergence of the derivatives
follows from the value bounds on the remote kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Filter
open Profile (Config Cutoff separation place)
open scoped Topology

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {χ ζ : Position → ℝ} {r s ε : ℝ}
    {D : E →L[ℝ] E} {w : E} {K : Kernel (Option ι) E V}

theorem drive_limit {β : Type*} {l : Filter β} {X : β → Config ι} {S : β → ℝ}
    {x : Config ι} (Y : Velocity) (D : E →L[ℝ] E) (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (he : 0 < ε) (hx : x ∈ clear ι r ε)
    (hS : Tendsto S l atTop) (hX : Tendsto X l (𝓝 x)) (w : E) (v : ι → E) :
    Tendsto (fun j => drive Y D (insideIntegral χ ζ ε (S j) K w) (X j) v -
      drive Y D (regulated χ ε K w) (X j) v) l (𝓝 0) := by
  have hi := inside_limit hK ht hχ hζ he hx hS hX w
  let R := fun (j : β) (u : ι → E) =>
    insideIntegral χ ζ ε (S j) K w (X j) u - regulated χ ε K w (X j) u
  have hu (i : ι) (_ : i ∈ Finset.univ) :
      Tendsto (fun j => Y.scale (place (X j) i) • (R j (slot D v i) - (3:ℝ) • R j v)) l (𝓝 0) := by
    have hc : Continuous Y.scale := by unfold Velocity.scale dotProduct; fun_prop
    have hh := (hc.comp (Profile.continuous_place i)).continuousAt.tendsto.comp hX
    simpa only [Function.comp_apply,smul_zero,sub_zero] using!
      hh.smul ((hi (slot D v i)).sub ((hi v).const_smul (3:ℝ)))
  have hs := tendsto_finsetSum Finset.univ hu
  rw [Finset.sum_const_zero] at hs
  apply hs.congr
  intro j
  unfold drive R
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←smul_sub,smul_sub (3:ℝ)]
  congr 1
  abel

theorem regulated_deriv {X : ℝ → Config ι} {t : ℝ}
    (Y : Velocity) (hk : WardLaw D K)
    (hl : ∀ y ∈ (separation (Option ι)).region, Slots K y)
    (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (he : 0 < ε)
    (hg : (r+1)*ε < (separation ι).val (X t))
    (hw : D w = 0) (hx : ∀ᶠ u in 𝓝 t, HasDerivAt X (Y.motion (X u)) u) (v : ι → E) :
    HasDerivAt (fun u => regulated χ ε K w (X u) v)
      (drive Y D (regulated χ ε K w) (X t) v -
        ∑ i, annulusFlux Y χ ε K w (X t) v i) t := by
  let B := fun u => ∑ i, annulusFlux Y χ ε K w (X u) v i
  let A := fun S u => drive Y D (insideIntegral χ ζ ε S K w) (X u) v
  let G := fun u => drive Y D (regulated χ ε K w) (X u) v
  let O := fun S u => ∫ z, outerTerm Y χ ζ ε S K w (X u) v z
  have h₀ : X t ∈ clear ι r ε := hg
  have hX := hx.self_of_nhds.continuousAt
  have ha : ∀ᶠ u in 𝓝 t, X u ∈ clear ι r ε :=
    hX.eventually ((clear_open _ _ _).mem_nhds h₀)
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 t
  have h₁ : Tendsto (fun p : ℝ × ℝ => p.1) l atTop := tendsto_fst
  have h₂ : Tendsto (fun p : ℝ × ℝ => X p.2) l (𝓝 (X t)) := hX.tendsto.comp tendsto_snd
  refine hasDerivAt_of_tendstoUniformlyOnFilter
    (f := fun S u => insideIntegral χ ζ ε S K w (X u) v)
    (f' := fun S u => A S u - B u + O S u)
    (g' := fun u => G u - B u) (l := atTop) ?_ ?_ ?_
  · have hd := drive_limit Y D hK ht hχ hζ he h₀ h₁ h₂ w v
    have ho := outer_limit Y hK ht hχ hζ he h₀ h₁ h₂ w v
    have hu : Tendsto (fun p : ℝ × ℝ => (A p.1 p.2-B p.2+O p.1 p.2)-(G p.2-B p.2)) l (𝓝 0) := by
      have hh := hd.add ho
      rw [zero_add] at hh
      refine hh.congr fun p => ?_
      unfold A O G
      abel
    refine Metric.tendstoUniformlyOnFilter_iff.mpr fun a h => ?_
    filter_upwards [Metric.tendsto_nhds.mp hu a h] with p hp
    rw [dist_zero_right] at hp
    rwa [dist_comm,dist_eq_norm]
  · have hh : Tendsto (fun p : ℝ × ℝ => p.2) l (𝓝 t) := tendsto_snd
    filter_upwards [h₁.eventually (eventually_gt_atTop 0),hh.eventually hx,
      hh.eventually ha,radius_grows h₁ h₂ r ε] with p hp hd hu hr
    exact inside_deriv Y hk hK hl hχ hζ he hp hw hu hr hd v
  filter_upwards [ha] with u hu
  have hv := inside_limit hK ht hχ hζ he hu (show Tendsto (fun S : ℝ => S) atTop atTop from tendsto_id)
    tendsto_const_nhds w v
  simpa only [id_eq,sub_add_cancel,zero_add] using
    hv.add (tendsto_const_nhds (x := regulated χ ε K w (X u) v))

end UniqueCFT.Rigidity.Ward
end
