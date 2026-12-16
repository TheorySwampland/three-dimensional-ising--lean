module

public import UniqueCFT.Analysis.Rigidity.Chain.Fill
public import UniqueCFT.Analysis.Rigidity.Chain.Primitive
public import UniqueCFT.Analysis.Rigidity.Curl
import UniqueCFT.Analysis.Rigidity.Chain.Modulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The original relative skew estimate gives the weighted chain
bound after every sufficiently small translation to a zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric Chain
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E}

private theorem c1_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (h : ContDiffAt ℝ 1 g 0) :
    ∃ B > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), ‖g x‖ ≤ B ∧ ∀ u, ‖fderiv ℝ g x u‖ ≤ B*‖u‖ := by
  let B := ‖g 0‖ + ‖fderiv ℝ g 0‖ + 1
  have h₁ : ‖g 0‖ < B := by unfold B; linarith only [norm_nonneg (fderiv ℝ g 0)]
  have h₂ : ‖fderiv ℝ g 0‖ < B := by unfold B; linarith only [norm_nonneg (g 0)]
  refine ⟨B,(norm_nonneg _).trans_lt h₁,?_⟩
  filter_upwards [h.continuousAt.norm.eventually (eventually_lt_nhds h₁),
    (h.continuousAt_fderiv one_ne_zero).norm.eventually (eventually_lt_nhds h₂)] with x hx hy
  exact ⟨hx.le,(fderiv ℝ g x).le_of_opNorm_le hy.le⟩

theorem Relative.chain_estimate (h : Relative G f) :
    ∃ K ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ x ∈ closedBall (0:E) r,
      ‖paired G f x‖ ≤ K*‖f x‖ ∧ ContDiffAt ℝ 1 (paired G f) x ∧
        ∀ u w, |fderiv ℝ (paired G f) x u w-fderiv ℝ (paired G f) x w u| ≤
          2*(K*‖f x‖)*‖u‖*‖w‖ := by
  obtain ⟨A,hA⟩ := h.skew
  obtain ⟨B,hB,hb⟩ := c1_bound h.field
  let K := max B (A+2*B)
  have hk : 0 ≤ K := hB.le.trans (le_max_left _ _)
  have hk' : A+2*B ≤ 2*K := by linarith only [hk,show A+2*B ≤ K from le_max_right _ _]
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hb.and (hA.and ((h.field.eventually (by simp)).and
      (h.regular.eventually (by simp)))))
  refine ⟨K,hk,r,hr,?_⟩
  intro x hx
  obtain ⟨⟨hd',hb'⟩,hs,hg,hf⟩ := hu hx
  refine ⟨(G x).le_of_opNorm_le (hd'.trans (le_max_left _ _)) _,hg.clm_apply hf,?_⟩
  exact paired_skew (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)
    hb' hk' hs

theorem Relative.chain_ball [ProperSpace E] (h : Relative G f) :
    ∃ K ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ y ∈ closedBall (0:E) (r/2),
      ∀ S ∈ 𝓝 (0:E), S ⊆ closedBall (0:E) (r/2) → f y = 0 →
      (∃ C ≥ (0:ℝ), Chain.Fills S (fun x => ‖f (y+x)‖) C) →
      (∀ x ∈ S, ‖paired G f (y+x)‖ ≤ K*‖f (y+x)‖) ∧
        ∃ H C, Primitive S (fun x => ‖f (y+x)‖) (fun x => paired G f (y+x)) H C := by
  obtain ⟨K,hK,r,hr,hu⟩ := h.chain_estimate
  let A := fderiv ℝ (paired G f)
  obtain ⟨σ,hσ,ht⟩ := Chain.taylor_modulus (A := A) (convex_closedBall (0:E) r)
    (isCompact_closedBall _ _) (fun x hx =>
      ((hu x hx).2.1.differentiableAt one_ne_zero).hasFDerivAt)
    (fun x hx => ((hu x hx).2.1.continuousAt_fderiv one_ne_zero).continuousWithinAt)
  refine ⟨K,hK,r,hr,?_⟩
  rintro y hy S hs hS hz ⟨C,hC,hfill⟩
  have hi (x : E) (hx : x ∈ S) : y+x ∈ closedBall (0:E) r := by
    have hx' := hS hx
    rw [mem_closedBall,dist_zero_right] at hx' hy ⊢
    exact (norm_add_le _ _).trans (by linarith only [hx',hy])
  let ω : Form E := fun x => paired G f (y+x)
  have hw (x : E) (hx : ‖f (y+x)‖ = 0) : ω x = 0 := by
    simp only [ω,paired,norm_eq_zero.mp hx,map_zero]
  have ht' (x : E) (hx : x ∈ S) (z : E) (hz : z ∈ S) :
      ‖ω z-ω x-A (y+x) (z-x)‖ ≤ σ ‖z-x‖*‖z-x‖ := by
    simpa only [add_sub_add_left_eq_sub] using ht _ (hi x hx) _ (hi z hz)
  obtain ⟨τ,hτ,hb⟩ := hfill.bound (A := fun x => A (y+x)) (K := K)
    (fun _ _ => norm_nonneg _) hw (fun x hx => (hu _ (hi x hx)).2.2) hσ ht'
  obtain ⟨H,hH⟩ := hb.primitive (mul_nonneg (hK.trans (le_max_left _ _)) hC)
    (mem_of_mem_nhds hs) (by rw [add_zero,hz,norm_zero]) hτ.tendsto
  exact ⟨fun x hx => (hu _ (hi x hx)).1,H,_,hH⟩

end UniqueCFT.Rigidity
end
