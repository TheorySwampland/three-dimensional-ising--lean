module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A joint limit of directional Ward readings identifies the derivative
of a pointwise limit along the corresponding local flow. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter Metric Set
open scoped Topology

/-- Bound every secant at a fixed positive time by a closed neighborhood
of the derivative limit, then pass to the pointwise limit at its endpoints. -/
private theorem transfer_slope {F G : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {b : ℝ}
    (hF : ∀ᶠ t in 𝓝 (0 : ℝ), Tendsto (fun r => F r t) (𝓝[>] 0) (𝓝 (f t)))
    (hG : Tendsto (fun z : ℝ × ℝ => G z.1 z.2) ((𝓝[>] 0) ×ˢ 𝓝 0) (𝓝 b))
    (hd : ∀ᶠ z : ℝ × ℝ in (𝓝[>] 0) ×ˢ 𝓝 0, HasDerivAt (F z.1) (G z.1 z.2) z.2) :
    Tendsto (slope f 0) (𝓝[>] 0) (𝓝 b) := by
  refine nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε => ?_
  obtain ⟨A, hA, B, hB, h⟩ := eventually_prod_iff.mp
    (hd.and (hG.eventually (closedBall_mem_nhds b hε)))
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hB.and hF)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with t ht hlt
  change 0 < t at ht
  change t < δ at hlt
  have hh (s) (hs : s ∈ Icc 0 t) : s ∈ closedBall (0 : ℝ) δ := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans hlt.le
  have hl := ((hball (hh t (right_mem_Icc.mpr ht.le))).2.sub hF.self_of_nhds).div_const (t - 0)
  rw [slope_def_field]
  refine isClosed_closedBall.mem_of_tendsto hl ?_
  filter_upwards [hA] with r hr
  have hderiv (s) (hs : s ∈ Icc 0 t) : HasDerivAt (F r) (G r s) s :=
    (h hr (hball (hh s hs)).1).1
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (F r) (G r) ht
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => hderiv s (Ioo_subset_Icc_self hs))
  rw [← he]
  exact (h hr (hball (hh s (Ioo_subset_Icc_self hs))).1).2

/-- Transport along a local integral curve of a C¹ field. Convergence
of the functions is only pointwise near the base point. The directional
derivatives are evaluated at positive parameter before taking any limit. -/
theorem transfer_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : E} {v : E → E} {F G : ℝ → E → ℝ} {f : E → ℝ} {b : ℝ}
    (hv : ContDiffAt ℝ 1 v x) (hf : DifferentiableAt ℝ f x)
    (hF : ∀ᶠ y in 𝓝 x, Tendsto (fun r => F r y) (𝓝[>] 0) (𝓝 (f y)))
    (hG : Tendsto (fun z : ℝ × E => G z.1 z.2) ((𝓝[>] 0) ×ˢ 𝓝 x) (𝓝 b))
    (hd : ∀ᶠ z : ℝ × E in (𝓝[>] 0) ×ˢ 𝓝 x,
      DifferentiableAt ℝ (F z.1) z.2 ∧ fderiv ℝ (F z.1) z.2 (v z.2) = G z.1 z.2) :
    fderiv ℝ f x (v x) = b := by
  obtain ⟨γ, hγ, δ, hδ, hflow⟩ :=
    hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  subst x
  have hcurve : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (v (γ t)) t :=
    eventually_of_mem (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)) hflow
  have ht := hcurve.self_of_nhds.continuousAt.tendsto
  have hm : Tendsto (fun z : ℝ × ℝ => (z.1, γ z.2))
      ((𝓝[>] 0) ×ˢ 𝓝 0) ((𝓝[>] 0) ×ˢ 𝓝 (γ 0)) :=
    tendsto_fst.prodMk (ht.comp tendsto_snd)
  have hlim := (hf.hasFDerivAt.comp_hasDerivAt 0 hcurve.self_of_nhds).tendsto_slope
  refine tendsto_nhds_unique (hlim.mono_left (nhdsGT_le_nhdsNE 0))
    (transfer_slope (F := fun r => F r ∘ γ) (G := fun r => G r ∘ γ)
      (ht.eventually hF) (hG.comp hm) ?_)
  filter_upwards [hm.eventually hd, tendsto_snd.eventually hcurve] with z hz hγ'
  exact (hz.1.hasFDerivAt.comp_hasDerivAt z.2 hγ').congr_deriv hz.2

end StressTensor.IsingIII.WardCharge.Conformal
