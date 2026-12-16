module

public import UniqueCFT.Analysis.Rigidity.Chain.StepRelative
public import UniqueCFT.Analysis.Rigidity.Chain.Hilbert
public import UniqueCFT.Analysis.Rigidity.Chain.Transform
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Positivity

/-! Convert a Euclidean simultaneous step into a primitive on the
original center space. Both the observation and the one-form are
transformed, so only the modulus and the numerical constants change. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric Chain
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E}

theorem Chain.HilbertStep.primitive {S : Set E} {ω : Form E} {K : ℝ} {σ : ℝ → ℝ}
    (h : HilbertStep S f) (hs : IsCompact S) (h₀ : 0 ∈ S) (hz : f 0 = 0)
    (hf : ContinuousOn f S) (hω : ContinuousOn ω S) (hw : ∀ x, f x = 0 → ω x = 0)
    (hk : 0 < K) (hσ : Modulus σ) (hc : Continuous σ)
    (ht : Triangles S (fun x => ‖f x‖) ω K σ) :
    ∃ H C, Primitive S (fun x => ‖f x‖) ω H C := by
  obtain ⟨e,C,hC,he⟩ := h
  have hs' : IsCompact (e ⁻¹' S) := e.toHomeomorph.isCompact_preimage.mpr hs
  have h₀' : 0 ∈ e ⁻¹' S := by rwa [mem_preimage,map_zero]
  have hf' : ContinuousOn (fun x => ‖e.symm (f (e x))‖) (e ⁻¹' S) :=
    (e.symm.continuous.comp_continuousOn (hf.comp e.continuous.continuousOn
      (mapsTo_preimage e S))).norm
  have hω' : ContinuousOn (pull e ω) (e ⁻¹' S) :=
    (hω.comp e.continuous.continuousOn (mapsTo_preimage e S)).clm_comp continuousOn_const
  have hw' (x) (hx : ‖e.symm (f (e x))‖ = 0) : pull e ω x = 0 := by
    have hx' : f (e x) = 0 := e.symm.injective ((norm_eq_zero.mp hx).trans (map_zero _).symm)
    rw [pull,hw _ hx',ContinuousLinearMap.zero_comp]
  have htri := ht.pullback e hk.le hσ
  have hp := scale_pos e
  have hc' : Continuous (fun t => σ (scale e*t)) :=
    hc.comp (continuous_const.mul continuous_id')
  have hm := hσ.scale hp.le
  have hb := he.bound hC hs' (fun _ _ => norm_nonneg _) hf' hω' hw' hm hc'
    (show 0 < K*(scale e)^3 by positivity) htri
  obtain ⟨H,hH⟩ := hb.primitive (by positivity) h₀' (by rw [map_zero,hz,map_zero,norm_zero])
    hm.tendsto
  exact ⟨_,_,push_primitive e hH⟩

theorem Relative.hilbert_ball [FiniteDimensional ℝ E] (h : Relative G f) :
    ∃ K ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ y ∈ closedBall (0:E) (r/2),
      ∀ S ∈ 𝓝 (0:E), IsCompact S → S ⊆ closedBall (0:E) (r/2) → f y = 0 →
      Chain.HilbertStep S (fun x => f (y+x)) →
      (∀ x ∈ S, ‖paired G f (y+x)‖ ≤ K*‖f (y+x)‖) ∧
        ∃ H C, Primitive S (fun x => ‖f (y+x)‖) (fun x => paired G f (y+x)) H C := by
  obtain ⟨K,hK,r,hr,hu⟩ := h.triangle_ball
  refine ⟨K,hK,r,hr,?_⟩
  intro y hy S hs hcomp hS hz hstep
  obtain ⟨hb,hv,hw',σ,hσ,hc,htri⟩ := hu y hy S hS
  have hw (x : E) (hx : f (y+x) = 0) : paired G f (y+x) = 0 := by
    simp only [paired,hx,map_zero]
  exact ⟨hb,hstep.primitive hcomp (mem_of_mem_nhds hs) (by rw [add_zero,hz])
    hv hw' hw (show 0 < K+1 by positivity) hσ hc htri⟩

end UniqueCFT.Rigidity
end
