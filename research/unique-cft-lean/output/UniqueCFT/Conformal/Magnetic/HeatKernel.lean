module

public import UniqueCFT.Conformal.Magnetic.HeatWindow
public import UniqueCFT.Conformal.Magnetic.TraceAverageLimit

/-! The heat kernel is bounded and continuous on all pairs of
spatial points. Its diagonal value is the original axial profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum.Wick
open scoped Topology

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {t : ℝ}

theorem heatKernel_continuous (hK : RepresentsSeparatedMoments μ K) (ht : 0 < t) :
    Continuous (heatKernel K t) := by
  have hp : 0 < timeShiftVec 2 t 0 := by rwa [timeVec_zero]
  have he : Continuous (fun z : Place × Place => (z, (0 : ℝ × ℝ))) :=
    continuous_id.prodMk continuous_const
  have hc := (separatedKernel_continuous hK hp).comp he
  simp only [Function.comp_def] at hc
  exact hc

theorem heatKernel_bound (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (ht : 0 < t) (z : Place × Place) :
    |heatKernel K t z| ≤ radial K (t/2) := by
  have hp : 0 < timeShiftVec 2 t 0 := by rwa [timeVec_zero]
  have h := separatedKernel_bound hμ hK hp z 0
  rw [timeVec_zero] at h
  exact h

theorem heatKernel_apply (K : CorrelationKernel) (ht : 0 < t) (z : Place × Place) :
    heatKernel K t z = radial K (radius (join 0 z.2 + timeShiftVec 2 t - join 0 z.1)) :=
  separatedKernel_apply K _ _ (t := 0) (by
    rw [timeVec_zero, Prod.fst_zero]
    exact (half_pos ht).le) le_rfl

theorem heatKernel_zero (K : CorrelationKernel) (ht : 0 < t) :
    heatKernel K t 0 = radial K t := by
  have he : timeShiftVec 2 t = (Pi.single 0 t : Point 2) := by
    funext i
    by_cases hi : i = 0 <;> simp [timeShiftVec, hi]
  rw [heatKernel_apply K ht, Prod.fst_zero, Prod.snd_zero, add_sub_cancel_left,
    he, TwoPoint.radius_axis ht]

theorem integrable_heatKernel (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (ht : 0 < t) (u v : trials) :
    Integrable (fun z => spatialWeight u v z * heatKernel K t z) := by
  refine ((spatialWeight_integrable u v).abs.mul_const (radial K (t/2))).mono'
    ((spatialWeight_continuous u v).mul (heatKernel_continuous hK ht)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (heatKernel_bound hμ hK ht z) (abs_nonneg _)

theorem UnitTrial.tendsto_heatKernel (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (ht : 0 < t)
    {ι : Type*} {l : Filter ι} {r s : ι → ℝ} {u v : ι → trials}
    (hu : ∀ i, UnitTrial (u i) (r i)) (hv : ∀ i, UnitTrial (v i) (s i))
    (hr : Tendsto r l (𝓝 0)) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun i => ∫ z, spatialWeight (u i) (v i) z * heatKernel K t z)
      l (𝓝 (radial K t)) := by
  rw [← heatKernel_zero K ht]
  exact UnitTrial.pair_limit hu hv hr hs (heatKernel_continuous hK ht)
    (heatKernel_bound hμ hK ht)

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
