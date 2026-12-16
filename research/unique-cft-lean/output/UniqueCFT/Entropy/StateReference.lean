module

public import UniqueCFT.Entropy.Kosaki.GermPrediction
public import UniqueCFT.Entropy.Contact.SeamDensity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Conditional expectation identities from strongly convergent ring
predictors. On the exterior only recovery is needed, since the desired
prediction already belongs to the smaller ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Kosaki Filter MeasureTheory Submodule
open scoped Topology RealInnerProductSpace

theorem projection_of_moving_identity
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : E →ₗᵢ[ℝ] H}
    {O R : Submodule ℝ E} [O.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    {A B : ℕ → Submodule ℝ H} [∀ n, (A n).HasOrthogonalProjection]
    [∀ n, (B n).HasOrthogonalProjection] (hr : R ≤ O)
    (ho : GermRecovery J O A) (hg : GermLimit J R B)
    {u v : ℕ → H} {x y : E} (hu : Tendsto u atTop (𝓝 (J x)))
    (hv : Tendsto v atTop (𝓝 (J y)))
    (he : ∀ᶠ n in atTop, (A n).starProjection (v n) = (B n).starProjection (u n)) :
    O.starProjection y = R.starProjection x := by
  apply eq_starProjection_of_mem_of_inner_eq_zero (hr (R.starProjection_apply_mem x))
  intro z hz
  have ht := (hv.sub (hg hu)).inner (𝕜 := ℝ) (ho z hz)
  rw [← map_sub, J.inner_map_map] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [he] with n hn
  rw [← hn]
  exact (starProjection_inner_eq_zero _ _ ((A n).starProjection_apply_mem _)).symm

variable {β : Type*} [m₀ : MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ]
    {V O R : MeasurableSpace β} {q : β → ℝ}

/-- An L² projection formula suffices for the ring conditional expectation
on every bounded observable. -/
theorem Planar.reference_of_projection (hv : V ≤ m₀) (ho : O ≤ m₀) (hr : R ≤ O)
    (h : ∀ g : β → ℝ, AEStronglyMeasurable[V] g μ → (∃ K : ℝ, ∀ᵐ ω ∂μ, |g ω| ≤ K) →
      ∀ hg : MemLp g 2 μ, ∃ hf : MemLp (fun ω => g ω * q ω) 2 μ,
      (condExpL2 ℝ ℝ ho (hf.toLp _) : Lp ℝ 2 μ) =
        (condExpL2 ℝ ℝ (hr.trans ho) (hg.toLp _) : Lp ℝ 2 μ)) :
    Planar.Reference μ V O R q := by
  intro g hm hb
  have hg : MemLp g 2 μ := MemLp.of_bound (hm.mono hv) hb.choose
    (by simpa only [Real.norm_eq_abs] using hb.choose_spec)
  obtain ⟨hf, he⟩ := h g hm hb hg
  have hl : (condExpL2 ℝ ℝ ho (hf.toLp _) : Lp ℝ 2 μ) =ᵐ[μ]
      μ[(fun ω => g ω * q ω) | O] := hf.condExpL2_ae_eq_condExp ho
  rw [he] at hl
  exact hl.symm.trans (hg.condExpL2_ae_eq_condExp (hr.trans ho))

end UniqueCFT.Entropy
end
