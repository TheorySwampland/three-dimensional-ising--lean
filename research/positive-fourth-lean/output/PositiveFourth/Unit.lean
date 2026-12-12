module

public import PositiveFourth.UnitMoment
public import NonGaussianQFT.Detection
public import NonGaussianQFT.ProbeTransfer
import NonzeroQFT.MomentCutoff
import NonzeroQFT.ProbeLimit

/-! A change of normalization probe on the very same reciprocal mesh. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw}

/-- The old normalization must be nonzero to recover the raw field. The new
one may even vanish at a coarse mesh, in which case its field is zero. -/
private theorem probeFieldLaw_eq_map_ratio (p q : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) (hp : normalization ν p a ≠ 0) :
    probeFieldLaw ν q a =
      (probeFieldLaw ν p a).map (fun ω => (normalization ν q a / normalization ν p a)⁻¹ • ω) := by
  have hm : Measurable (normalizedMagnetization ν p a) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probeFieldLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable hm]
  apply congrArg (fun g => ν.val.toMeasure.map g)
  funext σ
  simp only [Function.comp_apply, normalizedMagnetization, smul_smul]
  rw [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hp, one_mul]

/-- Positive variance in the original limit makes the reciprocal ratio of
standard deviations converge. Its powers transfer all mixed moments, while
integrability at every cutoff follows from continuity on spin space. -/
theorem ProbeMomentsConverge.changeProbe_of_pos {p : NormalizationProbe} {a : ℕ → ℝ}
    (hm : ProbeMomentsConverge ν p a μ) (ha : ∀ j, 0 < a j) (q : NormalizationProbe)
    (hpos : 0 < ∫ ω : TemperedField, (ω q.test)^2 ∂μ.toMeasure) :
    ProbeMomentsConverge ν q a (μ.map (fun ω =>
      (Real.sqrt (∫ ω : TemperedField, (ω q.test)^2 ∂μ.toMeasure))⁻¹ • ω)) := by
  have hsecond : Tendsto
      (fun j => ∫ ω : TemperedField, (ω q.test)^2 ∂(probeFieldLaw ν p (a j)).toMeasure)
      atTop (𝓝 (∫ ω : TemperedField, (ω q.test)^2 ∂μ.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_const] using (hm 2 (fun _ => q.test)).2.2
  have hratio : Tendsto (fun j => normalization ν q (a j) / normalization ν p (a j))
      atTop (𝓝 (Real.sqrt (∫ ω : TemperedField, (ω q.test)^2 ∂μ.toMeasure))) :=
    hsecond.sqrt.congr fun j => probeFieldLaw_sqrt_secondMoment ν p q (ha j)
  have hsd := Real.sqrt_pos.mpr hpos
  intro n f
  refine ⟨integrable_prod_fieldLaw_smul _ (hm n f).1, fun j => ?_, ?_⟩
  · exact integrable_probeFieldLaw_of_continuous ν q (ha j)
      (continuous_finsetProd _ fun i _ => continuous_eval_const (f i))
  · rw [mixedMoment_fieldLaw_smul]
    refine (((hratio.inv₀ hsd.ne').pow n).mul (hm n f).2.2).congr' ?_
    filter_upwards [hratio.eventually_const_lt hsd] with j hj
    have hp : normalization ν p (a j) ≠ 0 := fun hz => by simp [hz] at hj
    rw [probeFieldLaw_eq_map_ratio p q (ha j) hp, mixedMoment_fieldLaw_smul]

/-- Every probe fixes a single positive field multiplier. The weak limit,
all mixed moments and the nonzero OS limit use the original radii. -/
theorem FourthTangent.changeUnit {N : ℕ → ℕ} (h : FourthTangent ν N μ)
    (p : NormalizationProbe) :
    ∃ c : ℝ, 0 < c ∧
      let η := μ.map (fun ω => c • ω)
      IsProbeTangent ν p (inverseScale N) η ∧
      ProbeMomentsConverge ν p (inverseScale N) η ∧
      IsVarianceNormalized p η ∧ IsQFTTangent ν η := by
  have hpos := h.tangent.probe_secondMoment_pos h.moments p
  let c := (Real.sqrt (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have ht := h.tangent.changeProbe_of_pos h.moments p hpos
  have hm := h.moments.changeProbe_of_pos h.tangent.1.1 p hpos
  have hpair := h.qft.2.2.2.smul hc
  obtain ⟨z, hz⟩ := ht.exists_isFieldLimit hm
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ht.1.1 j)) hpair
  have hcenter (f : RealTest) :
      (∫ ω : TemperedField, ω f ∂(μ.map (fun ω => c • ω)).toMeasure) = 0 := by
    simpa only [pow_one, h.qft.2.1, mul_zero] using integral_pow_fieldLaw_smul μ c f 1
  refine ⟨c, hc, ht, hm, ?_, ⟨inverseScale N, z, ht.1, hz⟩, hcenter,
    h.qft.2.2.1.smul hc, hpair⟩
  refine ⟨fun f => ⟨?_, hcenter f⟩, ?_, ?_⟩
  · simpa only [Fin.prod_const, pow_one] using (hm 1 (fun _ => f)).1
  · simpa only [Fin.prod_const] using (hm 2 (fun _ => p.test)).1
  · rw [integral_pow_fieldLaw_smul]
    unfold c
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
