module

public import NonzeroQFT.SpectralPacketUncompact
import NonzeroQFT.SpectralPacketUnique

/-! Uniqueness of the joint energy and momentum measure. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory Set

private def packetPowerCoordinate (q : ℝ × EuclideanSpace ℝ (Fin 2)) : PacketPowerMomentum :=
  (⟨Real.exp (-max q.1 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩, q.2)

private theorem measurable_packetPowerCoordinate : Measurable packetPowerCoordinate := by
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.subtype_mk
  fun_prop

private theorem packetEnergyMeasure_map_packetPowerCoordinate
    (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2))) (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) :
    packetEnergyMeasure (μ.map packetPowerCoordinate) = μ := by
  have hE : Measurable packetEnergyCoordinate := by unfold packetEnergyCoordinate; fun_prop
  apply FiniteMeasure.toMeasure_injective
  simp only [packetEnergyMeasure, FiniteMeasure.toMeasure_map]
  rw [Measure.map_map hE measurable_packetPowerCoordinate]
  calc
    _ = Measure.map id μ.toMeasure := by
      apply Measure.map_congr
      filter_upwards [hμ] with q hq
      simp only [Function.comp_apply, packetEnergyCoordinate, packetPowerCoordinate,
        max_eq_left hq, Real.log_exp, neg_neg, id, Prod.eta]
    _ = μ.toMeasure := Measure.map_id

private theorem packetPowerFourier_map_packetPowerCoordinate
    (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2))) (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1)
    (t : ℝ) (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin 2)) :
    packetPowerFourier (μ.map packetPowerCoordinate) t y = packetEnergyFourier μ t y := by
  have htest : Continuous (fun z : PacketPowerMomentum =>
      (((z.1 : ℝ) ^ t : ℝ) : ℂ) * Complex.exp (Complex.I * (inner ℝ z.2 y : ℝ))) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const ht).comp
      (continuous_subtypeVal.comp continuous_fst))).mul (by fun_prop)
  rw [packetPowerFourier, FiniteMeasure.toMeasure_map,
    integral_map measurable_packetPowerCoordinate.aemeasurable htest.aestronglyMeasurable,
    packetEnergyFourier]
  apply integral_congr_ae
  filter_upwards [hμ] with q hq
  simp only [packetPowerCoordinate, max_eq_left hq, packetEnergyFourierKernel]
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Complex.exp_add,
    ← Complex.ofReal_exp, neg_mul, mul_comm q.1 t]

/-- The Fourier–Laplace transform determines a finite joint measure of nonnegative energy. -/
theorem packetEnergyFourier_injective (μ ν : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) (hν : ∀ᵐ q ∂ν.toMeasure, 0 ≤ q.1)
    (h : ∀ t, 0 ≤ t → ∀ y, packetEnergyFourier μ t y = packetEnergyFourier ν t y) : μ = ν := by
  have heq : μ.map packetPowerCoordinate = ν.map packetPowerCoordinate := by
    apply packetPowerFourier_injective
    intro t ht y
    rw [packetPowerFourier_map_packetPowerCoordinate μ hμ t ht,
      packetPowerFourier_map_packetPowerCoordinate ν hν t ht, h t ht y]
  rw [← packetEnergyMeasure_map_packetPowerCoordinate μ hμ,
    ← packetEnergyMeasure_map_packetPowerCoordinate ν hν, heq]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
