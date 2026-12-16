module

public import UniqueCFT.Analysis.Rigidity.Chain.Balance
public import UniqueCFT.Analysis.Rigidity.Chain.Relative
import UniqueCFT.Analysis.Rigidity.Chain.Modulus
import UniqueCFT.Analysis.Rigidity.Chain.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite simultaneous contraction step at each polygonal path
gives the same local primitive estimate as a continuous contraction.
The constants in the skew estimate are uniform under translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric Chain
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E}

theorem Chain.triangles_of_taylor {S : Set E} {ω : Form E}
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {v : E → ℝ} {K : ℝ} {σ : ℝ → ℝ}
    (hσ : Modulus σ) (hk : 0 ≤ K) (hv : ∀ x ∈ S, 0 ≤ v x)
    (ha : ∀ x ∈ S, ∀ a b, |A x a b-A x b a| ≤ 2*(K*v x)*‖a‖*‖b‖)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ‖ω y-ω x-A x (y-x)‖ ≤ σ ‖y-x‖*‖y-x‖) :
    Triangles S v ω (K+1) σ := by
  intro x hx y hy z hz d h₁ h₂
  have hu (w : E) (hw : w ∈ S) (hd : ‖w-x‖ ≤ d) :
      ‖ω w-ω x-A x (w-x)‖ ≤ σ d*‖w-x‖ :=
    (ht _ hx _ hw).trans (mul_le_mul_of_nonneg_right (hσ.mono hd) (norm_nonneg _))
  apply (edge_triangle (ha _ hx) (hu _ hy h₁) (hu _ hz h₂)).trans
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (norm_nonneg _)
  linarith only [hv _ hx,mul_nonneg hk (hσ.nonneg d)]

theorem Relative.triangle_ball [ProperSpace E] (h : Relative G f) :
    ∃ K ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ y ∈ closedBall (0:E) (r/2),
      ∀ S ⊆ closedBall (0:E) (r/2),
      (∀ x ∈ S, ‖paired G f (y+x)‖ ≤ K*‖f (y+x)‖) ∧
      ContinuousOn (fun x => f (y+x)) S ∧ ContinuousOn (fun x => paired G f (y+x)) S ∧
      ∃ σ, Modulus σ ∧ Continuous σ ∧ Triangles S (fun x => ‖f (y+x)‖)
        (fun x => paired G f (y+x)) (K+1) σ := by
  obtain ⟨K,hK,R,hR,hu⟩ := h.chain_estimate
  obtain ⟨s,hs',hf⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (h.regular.eventually (by simp))
  let r := min R s
  have hr := lt_min hR hs'
  let A := fderiv ℝ (paired G f)
  obtain ⟨μ,hμ,ht⟩ := Chain.taylor_modulus (A := A) (convex_closedBall (0:E) R)
    (isCompact_closedBall _ _) (fun x hx =>
      ((hu x hx).2.1.differentiableAt one_ne_zero).hasFDerivAt)
    (fun x hx => ((hu x hx).2.1.continuousAt_fderiv one_ne_zero).continuousWithinAt)
  obtain ⟨σ,hσ,hc,hb'⟩ := hμ.majorant
  refine ⟨K,hK,r,hr,?_⟩
  intro y hy S hS
  have hi' (x : E) (hx : x ∈ S) : y+x ∈ closedBall (0:E) r := by
    have hx' := hS hx
    rw [mem_closedBall,dist_zero_right] at hx' hy ⊢
    exact (norm_add_le _ _).trans (by linarith only [hx',hy])
  have hi (x : E) (hx : x ∈ S) : y+x ∈ closedBall (0:E) R :=
    closedBall_subset_closedBall (min_le_left _ _) (hi' x hx)
  let ω : Form E := fun x => paired G f (y+x)
  have ht' (x : E) (hx : x ∈ S) (z : E) (hz : z ∈ S) :
      ‖ω z-ω x-A (y+x) (z-x)‖ ≤ σ ‖z-x‖*‖z-x‖ := by
    have hh := ht _ (hi x hx) _ (hi z hz)
    rw [add_sub_add_left_eq_sub] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hb' _) (norm_nonneg _))
  have hv : ContinuousOn (fun x => f (y+x)) S := by
    intro x hx
    have he := hf (closedBall_subset_closedBall (min_le_right _ _) (hi' x hx))
    exact (he.continuousAt.comp (f := fun t => y+t)
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hw' : ContinuousOn ω S := fun x hx => ((hu _ (hi x hx)).2.1.continuousAt.comp
    (f := fun t => y+t) (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have htri := Chain.triangles_of_taylor (A := fun x => A (y+x))
    (v := fun x => ‖f (y+x)‖) hσ hK (fun _ _ => norm_nonneg _)
    (fun x hx => (hu _ (hi x hx)).2.2) ht'
  exact ⟨fun x hx => (hu _ (hi x hx)).1,hv,hw',σ,hσ,hc,htri⟩

theorem Relative.step_ball [ProperSpace E] (h : Relative G f) :
    ∃ K ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ y ∈ closedBall (0:E) (r/2),
      ∀ S ∈ 𝓝 (0:E), IsCompact S → S ⊆ closedBall (0:E) (r/2) → f y = 0 →
      (∃ C > (0:ℝ), Chain.Step S (fun x => ‖f (y+x)‖) C) →
      (∀ x ∈ S, ‖paired G f (y+x)‖ ≤ K*‖f (y+x)‖) ∧
        ∃ H C, Primitive S (fun x => ‖f (y+x)‖) (fun x => paired G f (y+x)) H C := by
  obtain ⟨K,hK,r,hr,hu⟩ := h.triangle_ball
  refine ⟨K,hK,r,hr,?_⟩
  rintro y hy S hs hcomp hS hz ⟨C,hC,hstep⟩
  obtain ⟨hb',hv,hw',σ,hσ,hc,htri⟩ := hu y hy S hS
  have hw (x : E) (hx : ‖f (y+x)‖ = 0) : paired G f (y+x) = 0 := by
    simp only [paired,norm_eq_zero.mp hx,map_zero]
  have hb := hstep.bound hC hcomp (fun _ _ => norm_nonneg _) hv.norm hw' hw hσ hc
    (by positivity : 0 < K+1) htri
  obtain ⟨H,hH⟩ := hb.primitive (by positivity) (mem_of_mem_nhds hs)
    (by rw [add_zero,hz,norm_zero]) hσ.tendsto
  exact ⟨hb',H,_,hH⟩

end UniqueCFT.Rigidity
end
