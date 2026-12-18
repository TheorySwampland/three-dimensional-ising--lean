module

public import StressTensor.Native.Fourier.Mass

/-! Identification of an exterior L² reading from bounded real
trigonometric probes. Compare the two finite positive parts of the
signed measure defined by the reading. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}
open scoped ENNReal

private def tilt (μ : FieldLaw) (w : TemperedField → ℝ) : Measure TemperedField :=
  μ.toMeasure.withDensity (fun ω => ENNReal.ofReal (w ω))

variable {w : TemperedField → ℝ}

private theorem finite_tilt (hw : MemLp w 2 μ.toMeasure) (hp : ∀ ω, 0 ≤ w ω) :
    IsFiniteMeasure (tilt μ w) := by
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mp
    (hw.integrable (by norm_num)).hasFiniteIntegral

private theorem integral_tilt (μ : FieldLaw) (hm : Measurable w) (hp : ∀ ω, 0 ≤ w ω)
    (f : TemperedField → ℝ) :
    (∫ ω, f ω ∂tilt μ w) = ∫ ω, w ω * f ω ∂μ.toMeasure := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

private theorem tilt_pair (hw : MemLp w 2 μ.toMeasure) (hm : Measurable w)
    (f : TemperedField → ℝ) (hf : MemLp f 2 μ.toMeasure) :
    (∫ ω, f ω ∂tilt μ (fun ω => max (w ω) 0)) -
      (∫ ω, f ω ∂tilt μ (fun ω => max (-w ω) 0)) = ∫ ω, w ω * f ω ∂μ.toMeasure := by
  let u (ω : TemperedField) := max (w ω) 0
  let v (ω : TemperedField) := max (-w ω) 0
  have hu : Measurable u := hm.max measurable_const
  have hv : Measurable v := hm.neg.max measurable_const
  have hd (ω) : u ω - v ω = w ω := posPart_sub_negPart (w ω)
  have hi : Integrable (fun ω => u ω * f ω) μ.toMeasure := hw.pos_part.integrable_mul hf
  have hj : Integrable (fun ω => v ω * f ω) μ.toMeasure := hw.neg_part.integrable_mul hf
  rw [integral_tilt μ hu (fun _ => le_max_right _ _),
    integral_tilt μ hv (fun _ => le_max_right _ _), ← integral_sub hi hj]
  simp only [← sub_mul, hd]

theorem cylinder_zero (hw : MemLp w 2 μ.toMeasure) (hm : Measurable w)
    (hc : ∀ f : Cylinder.Test V, ∫ ω, w ω * Real.cos (ω f.val) ∂μ.toMeasure = 0)
    (hs : ∀ f : Cylinder.Test V, ∫ ω, w ω * Real.sin (ω f.val) ∂μ.toMeasure = 0)
    {k : ℕ} (f : Fin k → Cylinder.Test V) {g : (Fin k → ℝ) → ℝ}
    (hg : Continuous g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    ∫ ω, w ω * g (Cylinder.read f ω) ∂μ.toMeasure = 0 := by
  let u (ω : TemperedField) := max (w ω) 0
  let v (ω : TemperedField) := max (-w ω) 0
  let : IsFiniteMeasure (tilt μ u) := finite_tilt hw.pos_part (fun _ => le_max_right _ _)
  let : IsFiniteMeasure (tilt μ v) := finite_tilt hw.neg_part (fun _ => le_max_right _ _)
  have htrig (φ : ℝ → ℝ) (hφ : Continuous φ) (h1 : ∀ t, |φ t| ≤ 1)
      (hz : ∀ f : Cylinder.Test V, ∫ ω, w ω * φ (ω f.val) ∂μ.toMeasure = 0)
      (f : Cylinder.Test V) :
      (∫ ω, φ (ω f.val) ∂tilt μ u) = ∫ ω, φ (ω f.val) ∂tilt μ v := by
    have hf : MemLp (fun ω : TemperedField => φ (ω f.val)) 2 μ.toMeasure :=
      MemLp.of_bound (hφ.comp (continuous_eval_const f.val)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h1 _)
    exact sub_eq_zero.mp ((tilt_pair hw hm _ hf).trans (hz f))
  have he := local_map_eq (htrig _ Real.continuous_cos Real.abs_cos_le_one hc)
    (htrig _ Real.continuous_sin Real.abs_sin_le_one hs) f
  have hi : MemLp (fun ω => g (Cylinder.read f ω)) 2 μ.toMeasure :=
    MemLp.of_bound (hg.measurable.comp (Cylinder.read_measurable f)).aestronglyMeasurable C
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  have hi' := congrArg (fun ρ => ∫ x, g x ∂ρ) he
  simp only [integral_map (Cylinder.read_measurable f).aemeasurable
    hg.aestronglyMeasurable] at hi'
  exact (tilt_pair hw hm _ hi).symm.trans (sub_eq_zero.mpr hi')

theorem project_zero (w : Ambient μ)
    (hc : ∀ f : Cylinder.Test V, ∫ ω, w ω * Real.cos (ω f.val) ∂μ.toMeasure = 0)
    (hs : ∀ f : Cylinder.Test V, ∫ ω, w ω * Real.sin (ω f.val) ∂μ.toMeasure = 0) :
    (KernelScale.space μ V).starProjection w = 0 := by
  refine Kernel.project_eq (Submodule.zero_mem _) ?_
  rintro q ⟨k,f,g,C,hf,hg,hb,hq⟩
  rw [inner_zero_right, L2.inner_def]
  refine Eq.trans ?_ (cylinder_zero (Lp.memLp w) (Lp.stronglyMeasurable w).measurable
    hc hs (fun i => ⟨f i,hf i⟩) hg hb)
  apply integral_congr_ae
  filter_upwards [hq] with ω hω
  rw [Real.inner_apply, hω, mul_comm]
  rfl

end StressTensor.Native.Fourier
end
