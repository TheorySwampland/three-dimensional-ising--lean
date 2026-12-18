module

public import StressTensor.Charge.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Shrinking windows reduce to integrals over a fixed compact set.
Only continuity on the zero-scale slice is required for convergence. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

theorem compact_integral_limit {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasureSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {s : Set X} (hs : IsCompact s) (f : ℝ → X → ℝ)
    (hzero : ∀ t x, x ∉ s → f t x = 0)
    (hm : ∀ t, AEStronglyMeasurable (f t) volume)
    (hc : ∀ x ∈ s, ContinuousAt (fun p : ℝ × X => f p.1 p.2) (0, x)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (f t) volume) ∧
    Tendsto (fun t => ∫ x, f t x) (𝓝[>] 0) (𝓝 (∫ x, f 0 x)) := by
  have h0 : ContinuousOn (f 0) s :=
    fun x hx => ((hc x hx).comp (f := fun y => (0, y))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn h0
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ s, ‖f t x‖ ≤ C + 1 := by
    refine hs.eventually_forall_of_forall_eventually fun x hx => ?_
    exact (hc x hx).norm.eventually_le_const (lt_add_of_le_of_pos (hC x hx) zero_lt_one)
  let B := s.indicator (fun _ => C + 1)
  have hi : Integrable B volume :=
    (integrable_indicator_iff hs.measurableSet).mpr (integrableOn_const hs.measure_lt_top.ne)
  have hB : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, ‖f t x‖ ≤ B x := by
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with t ht
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ s
    · rw [show B x = C + 1 from Set.indicator_of_mem hx _]
      exact ht x hx
    rw [hzero _ _ hx, show B x = 0 from Set.indicator_of_notMem hx _, norm_zero]
  refine ⟨hB.mono fun t ht => hi.mono' (hm t) ht, ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hm) hB hi
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · exact (hc x hx).tendsto.comp ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds
      tendsto_const_nhds)
  simp only [hzero _ _ hx, tendsto_const_nhds]

abbrev Pair := Point 2 × Point 2
abbrev Triple := Point 2 × Pair

def probes (t : ℝ) (q : Pair) : Config 2 2 := ![t ^ 2 • q.1, e + t ^ 2 • q.2]

/-- Common density factor for both magnetic windows. -/
def jac (t : ℝ) : ℝ := ((t ^ 2) ^ Module.finrank ℝ Pair)⁻¹

theorem pair_integral (F : Config 2 2 → ℝ) (t : ℝ) :
    (∫ q, F (probes t q)) = jac t * (∫ y, F y) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  let : Measure.IsAddHaarMeasure (volume : Measure Pair) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Point 2)) (volume : Measure (Point 2))
  let B : Pair → ℝ := fun q => F ![q.1, q.2]
  have hB : (∫ q, B q) = ∫ y, F y := by
    have he := (volume_preserving_finTwoArrow (Point 2)).symm
    rw [← he.integral_comp MeasurableEquiv.finTwoArrow.symm.measurableEmbedding]
    rfl
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun p : Pair => B ((0,e) + p)) (t ^ 2) (hR := sq_nonneg t)
  rw [smul_eq_mul, integral_add_left_eq_self B, hB] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change F (probes t q) = F ![0 + t ^ 2 • q.1, e + t ^ 2 • q.2]
  rw [zero_add]
  rfl

/-- Rescale the stress coordinate separately. Its t³ cancels the leading
singularity of the three-point kernel. -/
theorem triple_integral {F : Point 2 × Config 2 2 → ℝ} (hF : Integrable F volume)
    {t : ℝ} (ht : 0 < t) {G : Triple → ℝ} (hG : Integrable G volume)
    (h : ∀ u q, G (u, q) = t ^ 3 * F (t • u, probes t q)) :
    (∫ p, G p) = jac t * (∫ p, F p) := by
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  rw [Measure.volume_eq_prod (Point 2) Pair, Measure.volume_eq_prod (Point 2) (Config 2 2),
    integral_prod _ hG, integral_prod _ hF]
  have hh (u : Point 2) : (∫ q, G (u, q)) =
      t ^ 3 * (jac t * (∫ y, F (t • u, y))) := by
    simp_rw [h u, integral_const_mul]
    exact congrArg (t ^ 3 * ·) (pair_integral (fun y => F (t • u, y)) t)
  simp_rw [hh]
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun u => ∫ y, F (u, y)) t (hR := ht.le), hdim, smul_eq_mul,
    mul_left_comm, mul_inv_cancel_left₀ (pow_ne_zero 3 ht.ne')]

end StressTensor.Charge
end
