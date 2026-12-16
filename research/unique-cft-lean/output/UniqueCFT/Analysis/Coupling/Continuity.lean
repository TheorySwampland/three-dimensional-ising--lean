module

public import UniqueCFT.Analysis.Coupling.Pullback
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Strong continuity from generating coordinates

For a family of measure-preserving maps, pointwise convergence on a
countable generating family of real coordinates is enough for strong
convergence on L². The original sample space need not be metrizable.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {X : Type*} [m : MeasurableSpace X] {P : Measure X}
    {e : X → ℕ → ℝ} {u : Lp ℝ 2 P} {g : BoundedContinuousFunction (ℕ → ℝ) ℝ}

private theorem pullback_dist_sq {T : X → X} (hT : MeasurePreserving T P P)
    (hu : ⇑u =ᵐ[P] ⇑g ∘ e) :
    dist (Lp.compMeasurePreserving T hT u) u ^ 2 =
      ∫ x, (g (e (T x)) - g (e x))^2 ∂P := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving T hT u) u,
    Lp.coeFn_compMeasurePreserving u hT, hu, hT.quasiMeasurePreserving.ae_eq_comp hu]
    with x hsub hval h₁ h₂
  rw [hsub, Pi.sub_apply, hval, h₁, h₂]
  exact real_inner_self_eq_norm_sq _ |>.trans (by rw [Real.norm_eq_abs, sq_abs]; rfl)

variable [IsFiniteMeasure P] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {T : ι → X → X}

private theorem tendsto_pullback_bounded (he : Measurable e)
    (hT : ∀ i, MeasurePreserving (T i) P P) (ht : ∀ x, Tendsto (fun i => e (T i x)) l (𝓝 (e x)))
    (hu : ⇑u =ᵐ[P] ⇑g ∘ e) :
    Tendsto (fun i => Lp.compMeasurePreserving (T i) (hT i) u) l (𝓝 u) := by
  let F (i : ι) (x : X) := (g (e (T i x)) - g (e x))^2
  have hm (i : ι) : Measurable (F i) :=
    (((g.continuous.measurable.comp he).comp (hT i).measurable).sub
      (g.continuous.measurable.comp he)).pow_const _
  have hb (i : ι) (x : X) : ‖F i x‖ ≤ (‖g‖ + ‖g‖)^2 := by
    unfold F
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))) _
  have hh (x : X) : Tendsto (fun i => F i x) l (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, zero_pow (by decide : 2 ≠ 0), F] using
      ((((g.continuous.tendsto _).comp (ht x)).sub_const (g (e x))).pow 2)
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => 0) (μ := P) (l := l) (fun _ => (‖g‖ + ‖g‖)^2)
    (Eventually.of_forall fun i => (hm i).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall (hb i)) (integrable_const _)
    (Eventually.of_forall hh)
  rw [integral_zero] at h
  rw [tendsto_iff_dist_tendsto_zero]
  have hr := h.sqrt
  rw [Real.sqrt_zero] at hr
  refine hr.congr fun i => ?_
  unfold F
  rw [← pullback_dist_sq (hT i) hu, Real.sqrt_sq dist_nonneg]

theorem tendsto_pullback (he : Measurable e) (hm : m ≤ MeasurableSpace.comap e inferInstance)
    (hT : ∀ i, MeasurePreserving (T i) P P) (ht : ∀ x, Tendsto (fun i => e (T i x)) l (𝓝 (e x)))
    (f : Lp ℝ 2 P) :
    Tendsto (fun i => Lp.compMeasurePreserving (T i) (hT i) f) l (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, u, hd, hu⟩ := exists_coordinate_approximation he hm f (show 0 < ε / 3 by linarith)
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_pullback_bounded he hT ht hu)
    _ (show 0 < ε / 3 by linarith)] with i hi
  let L := Lp.compMeasurePreserving (E := ℝ) (p := 2) (T i) (hT i)
  have heq : dist (L f) (L u) = dist f u :=
    (Lp.isometry_compMeasurePreserving (hT i)).dist_eq _ _
  change dist (L f) f < ε
  change dist (L u) u < ε / 3 at hi
  linarith only [heq, hd, hi, dist_triangle (L f) (L u) f, dist_triangle_right (L u) f u]

end UniqueCFT.Coupling

end
