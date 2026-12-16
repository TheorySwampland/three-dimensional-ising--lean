module

public import UniqueCFT.Conformal.Magnetic.TraceSeparated

/-! Evaluation at a point by unit spatial windows. The two factors
may shrink at independent rates and with unrelated profiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Metric
open scoped Topology

variable {ι : Type*} {l : Filter ι} {r s : ι → ℝ} {u v : ι → trials}

private theorem average_limit {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ρ : Measure E} {x₀ : E} (w : ι → E → ℝ)
    (hi : ∀ i, Integrable (w i) ρ) (hp : ∀ i x, 0 ≤ w i x) (hm : ∀ i, ∫ x, w i x ∂ρ = 1)
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ x, w i x ≠ 0 → dist x x₀ < δ)
    {f : E → ℝ} (hc : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun i => ∫ x, w i x * f x ∂ρ) l (𝓝 (f x₀)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x₀)) _ (half_pos hε)
  filter_upwards [hs δ hδ] with i he
  have hf : Integrable (fun x => w i x * f x) ρ := by
    refine ((hi i).mul_const B).mono'
      ((hi i).aestronglyMeasurable.mul hc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp i x)]
    exact mul_le_mul_of_nonneg_left (hb x) (hp i x)
  have hu : (∫ x, w i x * f x ∂ρ) - f x₀ = ∫ x, w i x * (f x - f x₀) ∂ρ := by
    simp_rw [mul_sub]
    rw [integral_sub hf ((hi i).mul_const _), integral_mul_const, hm, one_mul]
  rw [dist_eq_norm, hu]
  refine (norm_integral_le_of_norm_le ((hi i).mul_const (ε/2))
    (Eventually.of_forall fun x => ?_)).trans_lt ?_
  · by_cases hx : w i x = 0
    · simp [hx]
    rw [norm_mul, Real.norm_of_nonneg (hp i x), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hd (he x hx)).le (hp i x)
  · rw [integral_mul_const, hm, one_mul]
    exact half_lt_self hε

theorem UnitTrial.average_limit (hu : ∀ i, UnitTrial (u i) (r i)) (hr : Tendsto r l (𝓝 0))
    {f : Place → ℝ} (hc : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun i => ∫ x, (u i).val x * f x) l (𝓝 (f 0)) := by
  refine Plane.average_limit (fun i => (u i).val) (fun _ => trial_integrable _)
    (fun i => (hu i).nonneg) (fun i => (hu i).mass) ?_ hc hb
  intro δ hδ
  filter_upwards [hr.eventually_lt_const hδ] with i hi
  exact fun _ hx => (mem_closedBall.mp ((hu i).support hx)).trans_lt hi

theorem UnitTrial.pair_limit (hu : ∀ i, UnitTrial (u i) (r i)) (hv : ∀ i, UnitTrial (v i) (s i))
    (hr : Tendsto r l (𝓝 0)) (hs : Tendsto s l (𝓝 0))
    {f : Place × Place → ℝ} (hc : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun i => ∫ z, spatialWeight (u i) (v i) z * f z) l (𝓝 (f 0)) := by
  refine Plane.average_limit (fun i => spatialWeight (u i) (v i))
    (fun _ => spatialWeight_integrable _ _) (fun i _ => mul_nonneg ((hu i).nonneg _)
      ((hv i).nonneg _)) ?_ ?_ hc hb
  · intro i
    rw [Measure.volume_eq_prod]
    unfold spatialWeight
    rw [integral_prod_mul, (hu i).mass, (hv i).mass, one_mul]
  · intro δ hδ
    filter_upwards [hr.eventually_lt_const hδ, hs.eventually_lt_const hδ] with i hi hj
    intro z hz
    have ha := mul_ne_zero_iff.mp hz
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_closedBall.mp ((hu i).support ha.1)).trans_lt hi,
      (mem_closedBall.mp ((hv i).support ha.2)).trans_lt hj⟩

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
