module

public import UniqueCFT.Conformal.Diamond.HeightError

/-! The truncated height integrals give a sequence of genuine linear
functionals with the prescribed inverse-length coefficient as limit.
The vertical coordinate provides a single truncation for every axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open MeasureTheory Set Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : Ω → ℝ} {c M q q₀ : ℝ}

/-- The uniform error from the small heights is negligible compared
with the length of the logarithmic averaging interval. -/
theorem tendsto_height_cut (hf : Measurable f) (hg : Measurable g)
    (hc : 0 < c) (hM : 0 < M)
    (hfq : ∀ s, c < s → μ.real {ω | s ≤ f ω} = q / s)
    (hgq : ∀ s, c < s → μ.real {ω | s ≤ g ω} = q₀ / s)
    (h : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ M * g ω) :
    Tendsto (fun t => (∫ ω in {ω | g ω < t}, f ω ∂μ) / Real.log (M*t/c)) atTop (𝓝 q) := by
  have hm : Tendsto (fun t : ℝ => M*t) atTop atTop := tendsto_id.const_mul_atTop hM
  have hl : Tendsto (fun t => Real.log (M*t/c)) atTop atTop :=
    Real.tendsto_log_atTop.comp (hm.atTop_div_const hc)
  have hb := (tendsto_const_nhds (x := μ.real univ * c + M*q₀)).div_atTop hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_gt_atTop c, hm.eventually (eventually_ge_atTop c),
    hl.eventually (eventually_gt_atTop (0 : ℝ))] with t ht ht' hl'
  rw [Real.norm_eq_abs, div_sub' hl'.ne', mul_comm _ q, abs_div, abs_of_pos hl']
  exact div_le_div_of_nonneg_right (height_cut_bound hf hg hc hM hfq hgq h ht ht') hl'.le

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F : Ω → V →ₗ[ℝ] ℝ}

/-- A vertically truncated first moment is linear on the whole
ambient vector space. -/
def heightMoment (hm : ∀ v, Measurable fun ω => F ω v)
    (hg : Measurable g) (hb : ∀ v, ∃ b : ℝ, 0 ≤ b ∧ ∀ᵐ ω ∂μ, |F ω v| ≤ b * g ω)
    (t : ℝ) : V →ₗ[ℝ] ℝ where
  toFun v := ∫ ω in {ω | g ω < t}, F ω v ∂μ
  map_add' v w := by
    have hi (x : V) : IntegrableOn (fun ω => F ω x) {ω | g ω < t} μ := by
      obtain ⟨b, hb', h⟩ := hb x
      exact (integrable_indicator_iff (measurableSet_lt hg measurable_const)).mp
        (integrable_height_cut (hm x) hg hb' h t)
    simp only [map_add]
    exact integral_add (hi v) (hi w)
  map_smul' a v := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, integral_const_mul]

/-- A shared height representation for all directions in S suffices.
No density or independence of angular and height coordinates is assumed. -/
theorem linear_approximation_of_height {S : Set V} {Q : V → ℝ}
    (hm : ∀ v, Measurable fun ω => F ω v) (hg : Measurable g)
    (hb : ∀ v, ∃ b : ℝ, 0 ≤ b ∧ ∀ᵐ ω ∂μ, |F ω v| ≤ b * g ω)
    (hc : 0 < c) (hM : 0 < M)
    (hgq : ∀ s, c < s → μ.real {ω | s ≤ g ω} = q₀ / s)
    (hfq : ∀ v ∈ S, ∀ s, c < s → μ.real {ω | s ≤ F ω v} = Q v / s)
    (h : ∀ v ∈ S, ∀ᵐ ω ∂μ, 0 ≤ F ω v ∧ F ω v ≤ M * g ω) :
    ∃ T : ℝ → V →ₗ[ℝ] ℝ, ∀ v ∈ S, Tendsto (fun t => T t v) atTop (𝓝 (Q v)) := by
  refine ⟨fun t => (Real.log (M*t/c))⁻¹ • heightMoment hm hg hb t, fun v hv => ?_⟩
  simpa only [LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul, heightMoment,
    LinearMap.coe_mk, AddHom.coe_mk] using
    tendsto_height_cut (hm v) hg hc hM (hfq v hv) hgq (h v hv)

end UniqueCFT.Diamond
end
