module

public import StressTensor.IsingIII.WardCharge.Surface.Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Group.Integral

/-! General polar integration in the physical Euclidean metric.
The radial Jacobian belongs to the ray measure. The angular integral
uses the full area of the Euclidean sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Set
open scoped ENNReal NNReal

/-- No probability normalization is applied to the directions. -/
theorem area_univ : area.real univ = 4 * Real.pi := by
  rw [area, Measure.toSphere_real_apply_univ]
  norm_num [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Ray := Ioi (0 : ℝ)

/-- Recover the noncentral points of the physical coordinate space by
the Euclidean polar homeomorphism, forgetting the L² norm and translating. -/
private theorem polar_map (o : Point 2) :
    MeasurePreserving (fun z : Direction × Ray => point o z.2 z.1)
      (area.prod (Measure.volumeIoiPow 2)) volume ∧
    MeasurableEmbedding (fun z : Direction × Ray => point o z.2 z.1) := by
  have hp := MeasurePreserving.symm (homeomorphUnitSphereProd Space).toMeasurableEquiv
    (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space - 1 = 2 := by simp [Space]
  rw [hd] at hp
  have hs := measurePreserving_subtypeVal (μa := (volume : Measure Space))
    (measurableSet_singleton (0 : Space)).compl
  rw [restrict_compl_singleton] at hs
  refine ⟨(measurePreserving_add_left volume o).comp
    ((PiLp.volume_preserving_ofLp (Fin 3)).comp (hs.comp hp)), ?_⟩
  exact (Homeomorph.addLeft o).measurableEmbedding.comp
    ((MeasurableEquiv.toLp 2 (Point 2)).symm.measurableEmbedding.comp
      ((MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : Space)).compl).comp
        (homeomorphUnitSphereProd Space).symm.measurableEmbedding))

private theorem radial_density (G : ℝ → ℝ)
    (hG : Integrable (fun t : Ray => G t) (Measure.volumeIoiPow 2)) :
    IntegrableOn (fun t => t ^ 2 * G t) (Ioi 0) ∧
      (∫ t : Ray, G t ∂Measure.volumeIoiPow 2) = ∫ t in Ioi (0 : ℝ), t ^ 2 * G t := by
  have hm : Measurable (fun t : Ray => Real.toNNReal (t.val ^ 2)) :=
    (measurable_subtypeVal.pow_const 2).real_toNNReal
  have he : (fun t : Ray => Real.toNNReal (t.val ^ 2) • G t) =
      (fun t : ℝ => t ^ 2 * G t) ∘ (Subtype.val : Ray → ℝ) := by
    funext t
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
    rfl
  simp only [Measure.volumeIoiPow, ENNReal.ofReal] at hG ⊢
  constructor
  · rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi, ← he]
    exact (integrable_withDensity_iff_integrable_smul hm).mp hG
  · rw [integral_withDensity_eq_integral_smul hm, he]
    exact integral_subtype_comap measurableSet_Ioi (fun t : ℝ => t ^ 2 * G t)

private theorem polar_formula (o : Point 2) {F : Point 2 → ℝ} (hF : Integrable F volume) :
    IntegrableOn (fun t => t ^ 2 * ∫ w : Direction, F (point o t w) ∂area) (Ioi (0 : ℝ)) ∧
      (∫ u, F u) = ∫ t in Ioi (0 : ℝ), t ^ 2 * ∫ w : Direction, F (point o t w) ∂area := by
  obtain ⟨hp, he⟩ := polar_map o
  have hi := (hp.integrable_comp_emb he).mpr hF
  have hd := radial_density (fun t => ∫ w : Direction, F (point o t w) ∂area)
    hi.integral_prod_right
  exact ⟨hd.1, (hp.integral_comp he F).symm.trans ((integral_prod_symm _ hi).trans hd.2)⟩

/-- The angular integral, weighted by physical surface area at radius t,
is integrable over all positive radii. -/
theorem polar_integrable (o : Point 2) {F : Point 2 → ℝ} (hF : Integrable F volume) :
    IntegrableOn (fun t => t ^ 2 * ∫ w : Direction, F (point o t w) ∂area) (Ioi (0 : ℝ)) :=
  (polar_formula o hF).1

/-- Polar decomposition about an arbitrary center, with no radiality
assumption on the integrand. -/
theorem polar_integral (o : Point 2) {F : Point 2 → ℝ} (hF : Integrable F volume) :
    (∫ u, F u) = ∫ t in Ioi (0 : ℝ), t ^ 2 * ∫ w : Direction, F (point o t w) ∂area :=
  (polar_formula o hF).2

end StressTensor.IsingIII.WardCharge.Surface
end
