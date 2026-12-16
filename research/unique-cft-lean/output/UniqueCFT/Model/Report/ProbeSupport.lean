module

public import UniqueCFT.Model.Report.Probe
import IsingI.Compose

/-! At a fixed tangent a change of support leaves all the normalized
one-window readings unchanged. Thus the strength of the gain test
can be fixed before the support and precision are chosen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Probe

open MeasureTheory Filter Restart QFTModel.Ising3D QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology Classical

variable {p : NormalizationTest} {μ : FieldLaw} {ρ t : ℝ}

theorem gauge_continuous : Continuous Restart.gauge := by
  unfold Restart.gauge
  fun_prop (disch := intro x; positivity)

def shrunk (μ : FieldLaw) (p : NormalizationTest) (t : ℝ) (ht : 0 < t) : RealTest :=
  (Real.sqrt (∫ ω : TemperedField, (ω (dilateTest t ht p.test))^2 ∂μ.toMeasure))⁻¹ •
    dilateTest t ht p.test

theorem reading_shrunk (h : IsFixedTangent p μ) (ht : 0 < t) (c : ℝ) :
    reading μ (c • shrunk μ p t ht) = reading μ (c • p.test) := by
  suffices hs : reading (transportLaw p μ t ht) (c • p.test) =
      reading μ (c • shrunk μ p t ht) by
    rw [h] at hs
    exact hs.symm
  let b := (Real.sqrt (∫ ω : TemperedField, (ω (dilateTest t ht p.test))^2 ∂μ.toMeasure))⁻¹
  let F : TemperedField → TemperedField := fun ω : TemperedField => b • ω.comp (dilateTest t ht)
  have hc : Continuous F := (continuous_const_smul _).comp (IsingI.continuous_comp_right _)
  have hg : Continuous (fun ω : TemperedField => Restart.gauge (ω (c • p.test))) :=
    gauge_continuous.comp (continuous_eval_const _)
  rw [reading_eq,reading_eq]
  simp only [transportLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable
    (IsingI.continuous_comp_right _).measurable]
  change (∫ ω : TemperedField, Restart.gauge (ω (c • p.test)) ∂μ.toMeasure.map F) = _
  rw [integral_map hc.measurable.aemeasurable
    hg.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    change Restart.gauge (F ω (c • p.test)) = Restart.gauge (ω (c • (b • dilateTest t ht p.test)))
    rw [map_smul,map_smul,map_smul]
    rfl

theorem small_test (h : IsFixedTangent p μ) (hp : HasCompactSupport ⇑p.test)
    (hr : 0 < ρ) :
    ∃ (f : RealTest) (r : ℝ), r < ρ ∧ r < 1/2 ∧
      tsupport ⇑f ⊆ Metric.closedBall 0 r ∧
      ∀ c : ℝ, reading μ (c • f) = reading μ (c • p.test) := by
  obtain ⟨R,hR⟩ := hp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨r,hr',hi⟩ := exists_between (lt_min hr (by norm_num : (0:ℝ) < 1/2))
  let t := (max R 0 + 1)/r
  have ht : 0 < t := div_pos (add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos) hr'
  refine ⟨shrunk μ p t ht,r,hi.trans_le (min_le_left _ _),hi.trans_le (min_le_right _ _),
    ?_,reading_shrunk h ht⟩
  have htr : R ≤ t*r := by
    unfold t
    rw [div_mul_cancel₀ _ hr'.ne']
    exact (le_max_left _ _).trans (le_add_of_nonneg_right one_pos.le)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hu : p.test (t • x) ≠ 0 := by
    intro he
    apply hx
    unfold shrunk
    rw [smul_apply,smul_eq_mul]
    exact mul_eq_zero_of_right _ he
  have hh := hR (subset_tsupport _ hu)
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hh
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_mul_le_mul_left (hh.trans htr) ht

end UniqueCFT.Report.Probe
end
