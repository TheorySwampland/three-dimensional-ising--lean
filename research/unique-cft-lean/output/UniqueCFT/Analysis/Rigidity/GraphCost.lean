module

public import UniqueCFT.Analysis.Rigidity.ContractionProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In coordinates consisting of a tangential variable and one
residual component, estimating the other components on the zero
section suffices. The graph and its section differ by at most a
constant times the absolute value of the added residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.LocalContraction

open Filter Set Metric
open scoped Topology

variable {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U]

theorem split_cost (e : E ≃L[ℝ] F × ℝ) {w : U → E}
    (h : LocalContraction (fun x => ‖(e (w x)).1‖ + ‖(e (w x)).2‖)) :
    LocalContraction (fun x => ‖w x‖) := by
  let L := (e : E →L[ℝ] F × ℝ)
  let B := (e.symm : F × ℝ →L[ℝ] E)
  let C := max 1 (max ‖B‖ (2*‖L‖))
  have h₁ : ‖B‖ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 2*‖L‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine h.compare (fun _ => by positivity) (fun _ => norm_nonneg _) (C := C) (le_max_left _ _)
    (.of_forall fun x => ?_)
  have ht : B (e (w x)) = w x := e.symm_apply_apply _
  constructor
  · have he : ‖e (w x)‖ ≤ ‖(e (w x)).1‖ + ‖(e (w x)).2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hl := B.le_opNorm (e (w x))
    rw [ht] at hl
    exact hl.trans (mul_le_mul h₁ he (norm_nonneg _) ((norm_nonneg _).trans h₁))
  · have hb : ‖e (w x)‖ ≤ ‖L‖ * ‖w x‖ := L.le_opNorm _
    linarith only [hb,norm_fst_le (e (w x)),norm_snd_le (e (w x)),
      mul_le_mul_of_nonneg_right h₂ (norm_nonneg (w x))]

omit [NormedSpace ℝ E] in
private theorem pair_bound {x y : E} {t L : ℝ} (hL : 0 ≤ L)
    (he : ‖x-y‖ ≤ L*t) : ‖x‖ + t ≤ (L+1)*(‖y‖+t) := by
  linarith only [he,norm_sub_norm_le x y,mul_nonneg hL (norm_nonneg y)]

theorem graph [CompleteSpace E] {w : E × ℝ → F} (e : F ≃L[ℝ] E × ℝ)
    {u : E} {k : E × ℝ → E} (hk : AnalyticAt ℝ k (u,0))
    (hw : ∀ᶠ z in 𝓝 ((0:E),(0:ℝ)), e (w z) = (k (u+z.1,z.2),z.2))
    (h : LocalContraction (fun x => ‖k (u+x,0)‖)) :
    LocalContraction (fun z => ‖w z‖) := by
  obtain ⟨L,S,hS,hl⟩ :=
    (hk.contDiffAt (n := 1)).hasStrictFDerivAt_fderiv one_ne_zero |>.exists_lipschitzOnWith
  have h₁ : Tendsto (fun z : E × ℝ => (u+z.1,z.2)) (𝓝 0) (𝓝 (u,0)) := by
    have hc : Continuous (fun z : E × ℝ => (u+z.1,z.2)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using hc.tendsto 0
  have h₂ : Tendsto (fun z : E × ℝ => (u+z.1,(0:ℝ))) (𝓝 0) (𝓝 (u,0)) := by
    have hc : Continuous (fun z : E × ℝ => (u+z.1,(0:ℝ))) :=
      (continuous_const.add continuous_fst).prodMk continuous_const
    simpa only [Prod.fst_zero,add_zero] using hc.tendsto 0
  apply split_cost e
  apply (h.add_norm ℝ (fun _ => norm_nonneg _)).compare (C := (L:ℝ)+1)
    (fun _ => by positivity) (fun _ => by positivity) (le_add_of_nonneg_left L.coe_nonneg)
  filter_upwards [hw,h₁ hS,h₂ hS] with z hz hu hv
  have he : ‖k (u+z.1,z.2)-k (u+z.1,0)‖ ≤ (L:ℝ)*‖z.2‖ := by
    have ht := lipschitzOnWith_iff_norm_sub_le.mp hl hu hv
    simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_zero,
      max_eq_right (norm_nonneg _)] using ht
  rw [hz]
  exact ⟨pair_bound L.coe_nonneg he,
    pair_bound L.coe_nonneg (by rwa [norm_sub_rev])⟩

end UniqueCFT.Rigidity.LocalContraction
end
