module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Analyticity into a closed linear subspace of a Banach space.
The subspace need not be complemented. Symmetrizing the coefficients
by taking actual derivatives preserves the original radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Filter Set
open scoped Topology Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Submodule ℝ F} [IsClosed (S : Set F)] {x : E}

theorem derivative_mem {f : E → F} (hf : AnalyticAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ S) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x v ∈ S := by
  have he : S.mkQL ∘ f =ᶠ[𝓝 x] 0 :=
    h.mono (fun _ hy => (Submodule.Quotient.mk_eq_zero _).mpr hy)
  have hd := (he.iteratedFDeriv ℝ n).eq_of_nhds
  rw [S.mkQL.iteratedFDeriv_comp_left (show ContDiffAt ℝ n f _ from hf.contDiffAt)
    (i := n) le_rfl,iteratedFDeriv_zero] at hd
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (congrArg (fun A : E [×n]→L[ℝ] F ⧸ S => A v) hd)

private theorem coefficient_bound {f : E → F} {p : FormalMultilinearSeries ℝ E F}
    {r : ENNReal} (h : HasFPowerSeriesOnBall f p x r) (n : ℕ) (v : Fin n → E) :
    ‖(n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f x v‖ ≤ ‖p n‖ * ∏ i, ‖v i‖ := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹),
    inv_mul_le_iff₀ (by positivity),h.iteratedFDeriv_eq_sum_of_completeSpace]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), (‖p n‖ * ∏ i, ‖v i‖) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      simpa only [Equiv.prod_comp σ (fun i => ‖v i‖)] using
        (p n).le_opNorm (fun i => v (σ i))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,nsmul_eq_mul]

theorem analytic_subspace {f : E → S} (hf : AnalyticAt ℝ (S.subtypeL ∘ f) x) :
    AnalyticAt ℝ f x := by
  let g := S.subtypeL ∘ f
  have hg : ∀ᶠ y in 𝓝 x, g y ∈ S := .of_forall fun y => (f y).property
  let P : FormalMultilinearSeries ℝ E S :=
    fun n => (n.factorial:ℝ)⁻¹ •
      (iteratedFDeriv ℝ n g x).codRestrict S (derivative_mem hf hg n)
  obtain ⟨p,r,hp⟩ := hf
  refine ⟨P,r,hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le ?_),hp.r_pos,?_⟩
  · intro n
    exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (coefficient_bound hp n)
  intro y hy
  have ht := hp.hasSum_iteratedFDeriv hy
  apply tendsto_subtype_rng.mpr
  simp only [Submodule.coe_sum]
  exact ht

end UniqueCFT.NormalFamily
end
