module

public import NonzeroQFT.SelectionInput
import NonzeroQFT.Magnetization
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A change of probe on the same mesh when its limiting second moment is positive. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

/-- Weak convergence is preserved by a convergent sequence of deterministic field
multipliers. Taking minima over compact intervals of multipliers gives continuous
lower bounds for the varying observables on the strong dual. -/
theorem tendsto_fieldLaw_smul {laws : ℕ → FieldLaw} {μ : FieldLaw} {s : ℕ → ℝ} {c : ℝ}
    (hw : Tendsto laws atTop (𝓝 μ)) (hs : Tendsto s atTop (𝓝 c)) :
    Tendsto (fun j => (laws j).map (fun ω => s j • ω)) atTop
      (𝓝 (μ.map (fun ω => c • ω))) := by
  let μs := fun j => ((laws j).map (fun ω => s j • ω)).toMeasure
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  refine BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
    (μs := μs) fun f _ => ?_
  let g (ω : TemperedField) (r : ℝ) := f (r • ω)
  have hg : Continuous (Function.uncurry g) :=
    f.continuous.comp (continuous_snd.smul continuous_fst)
  have hgr (ω : TemperedField) : Continuous (g ω) :=
    f.continuous.comp (continuous_id.smul continuous_const)
  let K (n : ℕ) := Metric.closedBall c (1 / ((n : ℝ) + 1))
  have hK (n) : IsCompact (K n) := isCompact_closedBall _ _
  have hmem (n) : K n ∈ 𝓝 c := Metric.closedBall_mem_nhds _ (by positivity)
  choose r hr he using fun n ω =>
    (hK n).exists_sInf_image_eq (nonempty_of_mem (hmem n)) (hgr ω).continuousOn
  have hb (n ω) : ‖sInf (g ω '' K n)‖ ≤ ‖f‖ := by
    rw [he n ω]
    exact f.norm_coe_le_norm _
  let b (n : ℕ) : TemperedField →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => sInf (g ω '' K n)) ((hK n).continuous_sInf hg) ‖f‖ (hb n)
  have ht (ω : TemperedField) : Tendsto (fun n => b n ω) atTop (𝓝 (g ω c)) := by
    have hr' : Tendsto (fun n => r n ω) atTop (𝓝 c) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => Metric.mem_closedBall.mp (hr n ω)) tendsto_one_div_add_atTop_nhds_zero_nat)
    exact ((hgr ω).continuousAt.tendsto.comp hr').congr fun n => (he n ω).symm
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ.toMeasure)
    (F := fun n ω => b n ω) (f := fun ω => g ω c) (fun _ => ‖f‖)
    (fun n => (b n).continuous.measurable.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall ht)
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_const_smul c).measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  refine le_of_tendsto' hlim fun n => ?_
  have hn := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw (b n)
  have hbound := BoundedContinuousFunction.isBounded_range_integral μs f
  obtain ⟨C, hC⟩ := hbound.bddAbove
  rw [← hn.liminf_eq]
  refine liminf_le_liminf ?_ hn.isBoundedUnder_ge
    (isBoundedUnder_of ⟨C, fun j => hC (Set.mem_range_self j)⟩).isCoboundedUnder_ge
  filter_upwards [hs.eventually_mem (hmem n)] with j hj
  dsimp only [μs]
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_const_smul (s j)).measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  exact integral_mono ((b n).integrable _) ((f.compContinuous
    ⟨_, continuous_const_smul (s j)⟩).integrable _) fun ω =>
      csInf_le ((hK n).bddBelow_image (hgr ω).continuousOn) (Set.mem_image_of_mem _ hj)

/-- On each positive mesh, the standard deviation of the new probe in the old
units is the quotient of the two lattice normalizations. -/
theorem probeFieldLaw_sqrt_secondMoment (ν : CriticalState) (p q : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) :
    Real.sqrt (∫ ω : TemperedField, (ω q.test)^2 ∂(probeFieldLaw ν p a).toMeasure) =
      normalization ν q a / normalization ν p a := by
  have he := probeFieldLaw_product_integral ν p (isMagnetizationAtMesh ha) q.test q.test
  simp only [← sq, ← div_eq_inv_mul] at he
  rw [he, Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _),
    Real.sqrt_sq (show 0 ≤ normalization ν p a from Real.sqrt_nonneg _)]
  rfl

private theorem probeFieldLaw_map_smul_ratio (ν : CriticalState) (p q : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) (hp : 0 < normalization ν p a) (hq : 0 < normalization ν q a) :
    (probeFieldLaw ν p a).map (fun ω => (normalization ν p a / normalization ν q a) • ω) =
      probeFieldLaw ν q a := by
  have hmeas : Measurable (normalizedMagnetization ν p a) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probeFieldLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable hmeas]
  exact congrArg (fun g => ν.val.toMeasure.map g)
    (funext fun σ => (normalizedMagnetization_changeProbe ν p q a σ hp hq).symm)

/-- A probe with positive limiting variance defines a new tangent along precisely
the original mesh. The new field law is the limit in the new units. -/
theorem IsProbeTangent.changeProbe_of_pos {ν : CriticalState} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (ht : IsProbeTangent ν p a μ)
    (hm : ProbeMomentsConverge ν p a μ) (q : NormalizationProbe)
    (hpos : 0 < ∫ ω : TemperedField, (ω q.test)^2 ∂μ.toMeasure) :
    IsProbeTangent ν q a (μ.map (fun ω =>
      (Real.sqrt (∫ ω : TemperedField, (ω q.test)^2 ∂μ.toMeasure))⁻¹ • ω)) := by
  have hsecond : Tendsto
      (fun j => ∫ ω : TemperedField, (ω q.test)^2 ∂(probeFieldLaw ν p (a j)).toMeasure)
      atTop (𝓝 (∫ ω : TemperedField, (ω q.test)^2 ∂μ.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_const] using (hm 2 (fun _ => q.test)).2.2
  have hratio : Tendsto (fun j => normalization ν q (a j) / normalization ν p (a j))
      atTop (𝓝 (Real.sqrt (∫ ω : TemperedField, (ω q.test)^2 ∂μ.toMeasure))) :=
    hsecond.sqrt.congr fun j => probeFieldLaw_sqrt_secondMoment ν p q (ht.1.1 j)
  have hsd := Real.sqrt_pos.mpr hpos
  refine ⟨ht.1, (tendsto_fieldLaw_smul ht.2 (hratio.inv₀ hsd.ne')).congr' ?_⟩
  filter_upwards [hratio.eventually_const_lt hsd] with j hj
  have hp : 0 < normalization ν p (a j) :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) fun hz => by simp [← hz] at hj
  have hq : 0 < normalization ν q (a j) := by
    simpa only [zero_mul] using (lt_div_iff₀ hp).mp hj
  rw [inv_div]
  exact probeFieldLaw_map_smul_ratio ν p q (ht.1.1 j) hp hq

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
