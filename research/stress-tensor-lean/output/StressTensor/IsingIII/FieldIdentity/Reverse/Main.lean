module

public import UniqueCFT.Conformal.Domain.Smooth
public import Mathlib.LinearAlgebra.LinearPMap
import UniqueCFT.Conformal.Magnetic.TimeDomain
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Recovering a graph pair by smoothing in time

The operator need only be defined on the smooth vectors. For each nonzero
width the dense family of matrix elements identifies its value on the
smoothed input. The two coordinates then converge in norm separately.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.FieldIdentity

open UniqueCFT.Diamond.Domain Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem curve_average_tendsto {Y : ℝ → E} (hc : Continuous Y) {f : ℝ → ℝ}
    (hf : Continuous f) (hk : HasCompactSupport f) (hi : ∫ s, f s = 1) :
    Tendsto (fun r : ℝ => ∫ s, f s • Y (r * s)) (𝓝[>] 0) (𝓝 (Y 0)) := by
  have he (r : ℝ) : (∫ s in tsupport f, f s • Y (r * s)) = ∫ s, f s • Y (r * s) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    rw [image_eq_zero_of_notMem_tsupport hs, zero_smul]
  have hct : Continuous (fun r : ℝ => ∫ s, f s • Y (r * s)) := by
    simp_rw [← he]
    exact continuous_parametric_integral_of_continuous
      (f := fun r s : ℝ => f s • Y (r * s))
      ((hf.comp continuous_snd).smul (hc.comp (continuous_fst.mul continuous_snd))) hk
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa only [zero_mul, integral_smul_const, hi, one_smul] using hct.tendsto 0

variable (U : OneParameterUnitaryGroup E) {T : E →ₗ.[ℂ] E} {x y : E} {Y : ℝ → E} {D : Set E}

private theorem smoothed_pair_mem (hD : Dense D)
    (hs : ∀ u, SmoothVector U u → u ∈ T.domain) (hc : Continuous Y)
    (h : ∀ z ∈ D, ∃ w : E, (∀ u : T.domain, ⟪z, T u⟫_ℂ = ⟪w, (u : E)⟫_ℂ) ∧
      ∀ t : ℝ, ⟪w, U.U t x⟫_ℂ = ⟪z, Y t⟫_ℂ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) {r : ℝ} (hr : r ≠ 0) :
    (window U f r x, ∫ s, f s • Y (r * s)) ∈ T.graph := by
  let u : T.domain := ⟨window U f r x, hs _ (UniqueCFT.Magnetic.smooth_window U hf hk hr x)⟩
  refine T.mem_graph_iff.mpr ⟨u, rfl, ?_⟩
  change T u = ∫ s, f s • Y (r * s)
  have hi : Integrable (fun s => f s • Y (r * s)) :=
    (hf.continuous.smul (hc.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (hk.smul_right (f' := fun s => Y (r * s)))
  have hclosed : IsClosed {z : E | ⟪z, T u⟫_ℂ = ⟪z, ∫ s, f s • Y (r * s)⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  apply ext_inner_left ℂ
  intro v
  apply closure_minimal _ hclosed (hD v)
  intro z hz
  obtain ⟨w, hw, ht⟩ := h z hz
  change ⟪z, T u⟫_ℂ = ⟪z, ∫ s, f s • Y (r * s)⟫_ℂ
  rw [hw u]
  change ⟪w, window U f r x⟫_ℂ = _
  rw [window, ← integral_inner (integrable_window U hf.continuous hk r x), ← integral_inner hi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_right, ht]

/-- A continuous candidate image along a time orbit determines a point in
the closed graph if the weak identities hold on a dense family of tests.
Neither an adjoint core nor closedness of the original operator is needed. -/
theorem graph_mem_of_time_smoothing (hD : Dense D)
    (hs : ∀ u, SmoothVector U u → u ∈ T.domain) (hc : Continuous Y) (hy : Y 0 = y)
    (h : ∀ z ∈ D, ∃ w : E, (∀ u : T.domain, ⟪z, T u⟫_ℂ = ⟪w, (u : E)⟫_ℂ) ∧
      ∀ t : ℝ, ⟪w, U.U t x⟫_ℂ = ⟪z, Y t⟫_ℂ) :
    (x, y) ∈ T.graph.topologicalClosure := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let f := b.normed volume
  have hf : ContDiff ℝ ∞ f := b.contDiff_normed
  have hk : HasCompactSupport f := b.hasCompactSupport_normed
  have hi : ∫ s, f s = 1 := b.integral_normed
  have hx := window_tendsto U hf.continuous hk hi x
  have ht := curve_average_tendsto hc hf.continuous hk hi
  rw [hy] at ht
  apply T.graph.isClosed_topologicalClosure.mem_of_tendsto (hx.prodMk_nhds ht)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact T.graph.le_topologicalClosure (smoothed_pair_mem U hD hs hc h hf hk hr.ne')

end StressTensor.IsingIII.FieldIdentity
