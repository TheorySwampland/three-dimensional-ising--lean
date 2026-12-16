module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A locally bounded family of operators that is entire on a dense set
of vectors is entire on each vector. The product rule with a moving
vector follows directly from convergence of the two difference quotients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Local operator bounds, independent of the vector being tested. -/
def LocallyBoundedOp (A : ℂ → E →L[ℂ] F) : Prop :=
  ∀ z, ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ‖A w‖ ≤ C

variable {A : ℂ → E →L[ℂ] F}

/-- Strong convergence of the input implies locally uniform convergence
after applying the family. -/
theorem LocallyBoundedOp.uniform {ι : Type*} (hb : LocallyBoundedOp A) {l : Filter ι}
    {u : ι → E} {x : E} (hu : Tendsto u l (𝓝 x)) :
    TendstoLocallyUniformly (fun i z => A z (u i)) (fun z => A z x) l := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε z
  obtain ⟨C, hC, hz⟩ := hb z
  refine ⟨{w | ‖A w‖ ≤ C}, hz, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hu (ε / C) (div_pos hε hC)] with i hi
  intro w hw
  rw [dist_eq_norm, ← map_sub]
  refine ((A w).le_of_opNorm_le hw _).trans_lt ?_
  rw [← dist_eq_norm, dist_comm]
  exact (lt_div_iff₀' hC).mp hi

/-- The dense set need not be a subspace. -/
theorem LocallyBoundedOp.differentiable [CompleteSpace F] (hb : LocallyBoundedOp A)
    {S : Set E} (hd : Dense S) (hf : ∀ x ∈ S, Differentiable ℂ (fun z => A z x))
    (x : E) : Differentiable ℂ (fun z => A z x) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
  have h := tendstoLocallyUniformlyOn_univ.mpr (hb.uniform ht)
  exact differentiableOn_univ.mp (h.differentiableOn
    (.of_forall fun i => (hf _ (hu i)).differentiableOn) isOpen_univ)

/-- Strong continuity controls evaluation at any convergent vector,
including a moving difference quotient. -/
theorem LocallyBoundedOp.tendsto_apply (hb : LocallyBoundedOp A) {z : ℂ} {l : Filter ℂ}
    (hl : l ≤ 𝓝 z) {u : ℂ → E} {x : E} (hu : Tendsto u l (𝓝 x))
    (hc : ContinuousAt (fun w => A w x) z) :
    Tendsto (fun w => A w (u w)) l (𝓝 (A z x)) := by
  obtain ⟨C, _, hC⟩ := hb z
  have ht : Tendsto (fun w => A w (u w - x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul C)
    filter_upwards [hC.filter_mono hl] with w hw
    exact (A w).le_of_opNorm_le hw _
  simpa only [map_sub, sub_add_cancel, zero_add] using ht.add (hc.tendsto.mono_left hl)

/-- Apply an entire family to an entire vector, without assuming
differentiability in operator norm. -/
theorem LocallyBoundedOp.differentiable_apply (hb : LocallyBoundedOp A)
    (ha : ∀ x, Differentiable ℂ (fun z => A z x))
    {u : ℂ → E} (hu : Differentiable ℂ u) :
    Differentiable ℂ (fun z => A z (u z)) := by
  intro z
  have ht := hb.tendsto_apply nhdsWithin_le_nhds (hu z).hasDerivAt.tendsto_slope
    (ha _).continuous.continuousAt
  have hs := ((ha (u z)) z).hasDerivAt.tendsto_slope
  refine (hasDerivAt_iff_tendsto_slope.mpr ((ht.add hs).congr' ?_)).differentiableAt
  refine .of_forall fun w => ?_
  simp only [slope_def_module, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

end UniqueCFT.Modular
end
