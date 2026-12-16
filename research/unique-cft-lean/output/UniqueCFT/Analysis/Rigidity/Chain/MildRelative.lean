module

public import UniqueCFT.Analysis.Rigidity.Chain.HilbertRelative
public import UniqueCFT.Analysis.Rigidity.Chain.MildHilbert
public import UniqueCFT.Analysis.Rigidity.Chain.MildBalance
import UniqueCFT.Analysis.Rigidity.Chain.RootModulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The Euclidean observation may be controlled by a step whose
adjacent lengths grow slowly. A continuous modulus with square-root
dilation handles the Taylor remainders on these edges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric Chain
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E}

namespace Chain

theorem Triangles.root {S : Set E} {ω : Form E} {K : ℝ} {σ : ℝ → ℝ} {v : E → ℝ}
    (ht : Triangles S v ω K σ) (hk : 0 ≤ K) (hs : IsCompact S) (hσ : Modulus σ) :
    ∃ τ, Modulus τ ∧ Continuous τ ∧ RootGrowth τ ∧ Triangles S v ω K τ := by
  obtain ⟨b,hb⟩ := hs.exists_bound_of_continuousOn (f := id) continuousOn_id
  let B := 2*|b|+1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨τ,hτ,hc,hu,hg⟩ := hσ.root_majorant hB
  refine ⟨τ,hτ,hc,hg,?_⟩
  intro x hx y hy z hz d hd he
  have hb' (w : E) (hw : w ∈ S) : ‖w-x‖ ≤ B := by
    have hw' : ‖w‖ ≤ b := hb _ hw
    have hx' : ‖x‖ ≤ b := hb _ hx
    unfold B
    linarith only [norm_sub_le w x,hw',hx',le_abs_self b]
  apply (ht _ hx _ hy _ hz (min d B) (le_min hd (hb' y hy)) (le_min he (hb' z hz))).trans
  have hh := (hu (min d B) (min_le_right _ _)).trans (hτ.mono (min_le_left _ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hh _) hk) (norm_nonneg _)) (norm_nonneg _)

def SizedHilbertStep (S : Set E) (f : E → E) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E, ∃ C > (0:ℝ), ∃ L,
    SizedStep (e ⁻¹' S) (fun x => ‖e.symm (f (e x))‖) C L

theorem MildHilbertStep.sized {S : Set E} (h : MildHilbertStep S f) : SizedHilbertStep S f := by
  obtain ⟨e,C,hC,he⟩ := h
  exact ⟨e,C,hC,Length.norm _,he⟩

theorem SizedHilbertStep.primitive {S : Set E} {ω : Form E} {K : ℝ} {σ : ℝ → ℝ}
    (h : SizedHilbertStep S f) (hs : IsCompact S) (h₀ : 0 ∈ S) (hz : f 0 = 0)
    (hf : ContinuousOn f S) (hω : ContinuousOn ω S) (hw : ∀ x, f x = 0 → ω x = 0)
    (hk : 0 < K) (hσ : Modulus σ) (ht : Triangles S (fun x => ‖f x‖) ω K σ) :
    ∃ H C, Primitive S (fun x => ‖f x‖) ω H C := by
  obtain ⟨e,C,hC,L,he⟩ := h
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
  have hk' : 0 < K*(scale e)^3 := by positivity
  obtain ⟨τ,hτ,hc,hg,ht'⟩ := htri.root hk'.le hs' (hσ.scale hp.le)
  have hb := he.bound hC hs' (fun _ _ => norm_nonneg _) hf' hω' hw' hτ hc hg hk' ht'
  have hL := L.pos
  obtain ⟨H,hH⟩ := hb.primitive (by positivity) h₀' (by rw [map_zero,hz,map_zero,norm_zero])
    (hτ.scale hL.le).tendsto
  exact ⟨_,_,push_primitive e hH⟩

end Chain

theorem Relative.sized_ball [FiniteDimensional ℝ E] (h : Relative G f) :
    ∃ K ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ y ∈ closedBall (0:E) (r/2),
      ∀ S ∈ 𝓝 (0:E), IsCompact S → S ⊆ closedBall (0:E) (r/2) → f y = 0 →
      Chain.SizedHilbertStep S (fun x => f (y+x)) →
      (∀ x ∈ S, ‖paired G f (y+x)‖ ≤ K*‖f (y+x)‖) ∧
        ∃ H C, Primitive S (fun x => ‖f (y+x)‖) (fun x => paired G f (y+x)) H C := by
  obtain ⟨K,hK,r,hr,hu⟩ := h.triangle_ball
  refine ⟨K,hK,r,hr,?_⟩
  intro y hy S hs hcomp hS hz hstep
  obtain ⟨hb,hv,hw',σ,hσ,_,htri⟩ := hu y hy S hS
  have hw (x : E) (hx : f (y+x) = 0) : paired G f (y+x) = 0 := by
    simp only [paired,hx,map_zero]
  exact ⟨hb,hstep.primitive hcomp (mem_of_mem_nhds hs) (by rw [add_zero,hz])
    hv hw' hw (show 0 < K+1 by positivity) hσ htri⟩

theorem Relative.mild_ball [FiniteDimensional ℝ E] (h : Relative G f) :
    ∃ K ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ y ∈ closedBall (0:E) (r/2),
      ∀ S ∈ 𝓝 (0:E), IsCompact S → S ⊆ closedBall (0:E) (r/2) → f y = 0 →
      Chain.MildHilbertStep S (fun x => f (y+x)) →
      (∀ x ∈ S, ‖paired G f (y+x)‖ ≤ K*‖f (y+x)‖) ∧
        ∃ H C, Primitive S (fun x => ‖f (y+x)‖) (fun x => paired G f (y+x)) H C := by
  obtain ⟨K,hK,r,hr,hu⟩ := h.sized_ball
  exact ⟨K,hK,r,hr,fun y hy S hs hcomp hS hz hstep => hu y hy S hs hcomp hS hz hstep.sized⟩

end UniqueCFT.Rigidity
end
