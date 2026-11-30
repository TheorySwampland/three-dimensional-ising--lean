module

public import NonzeroQFT.SpectralPacketCompactness
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Recover a joint finite energy measure from the compact power representation. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory Set
open scoped Topology

private theorem tendsto_packetPowerFourier_zero_right_restrict
    (ρ : FiniteMeasure PacketPowerMomentum) :
    Tendsto (fun t => packetPowerFourier ρ t 0) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝 (∫ _z in {z : PacketPowerMomentum | (z.1 : ℝ) ≠ 0}, (1 : ℂ) ∂ρ.toMeasure)) := by
  let s : Set PacketPowerMomentum := {z | (z.1 : ℝ) ≠ 0}
  have hs : MeasurableSet s := (measurableSet_eq_fun
    (measurable_subtypeVal.comp measurable_fst) measurable_const).compl
  have hpos : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, 0 < t := self_mem_nhdsWithin
  have hpow (t : ℝ) : packetPowerFourier ρ t 0 =
      ∫ z : PacketPowerMomentum, (((z.1 : ℝ) ^ t : ℝ) : ℂ) ∂ρ.toMeasure := by
    simp [packetPowerFourier]
  simp_rw [hpow]
  rw [← integral_indicator hs]
  apply tendsto_integral_filter_of_norm_le_const (F :=
    fun t (z : PacketPowerMomentum) => (((z.1 : ℝ) ^ t : ℝ) : ℂ))
  · exact hpos.mono fun t ht => (Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const ht.le).comp
        (continuous_subtypeVal.comp continuous_fst))).aestronglyMeasurable
  · refine ⟨1, hpos.mono fun t ht => ae_of_all _ fun z => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg z.1.property.1 t)]
    exact Real.rpow_le_one z.1.property.1 z.1.property.2 ht.le
  · refine ae_of_all _ fun z => ?_
    by_cases hz : (z.1 : ℝ) = 0
    · have hzs : z ∉ s := by simpa [s] using hz
      rw [indicator_of_notMem hzs]
      exact tendsto_const_nhds.congr' (hpos.mono fun t ht => by simp [hz, Real.zero_rpow ht.ne'])
    · have hzs : z ∈ s := hz
      rw [indicator_of_mem hzs]
      have hc := Complex.continuous_ofReal.comp (Real.continuous_const_rpow hz)
      simpa [Function.comp_def] using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto

/-- Right continuity of the zero-momentum transform at time zero excludes mass at
the zero power coordinate. -/
theorem ae_pos_of_continuousWithinAt_packetPowerFourier (ρ : FiniteMeasure PacketPowerMomentum)
    (hρ : ContinuousWithinAt (fun t => packetPowerFourier ρ t 0) (Ici 0) 0) :
    ∀ᵐ z ∂ρ.toMeasure, 0 < (z.1 : ℝ) := by
  let s : Set PacketPowerMomentum := {z | (z.1 : ℝ) ≠ 0}
  have hs : MeasurableSet s := (measurableSet_eq_fun
    (measurable_subtypeVal.comp measurable_fst) measurable_const).compl
  have heq : (∫ _z in s, (1 : ℂ) ∂ρ.toMeasure) =
      ∫ _z : PacketPowerMomentum, (1 : ℂ) ∂ρ.toMeasure := by
    simpa [s, packetPowerFourier] using tendsto_nhds_unique
      (tendsto_packetPowerFourier_zero_right_restrict ρ) (hρ.mono Ioi_subset_Ici_self).tendsto
  have hfull : ρ.toMeasure s = ρ.toMeasure univ := by
    rw [setIntegral_const, integral_const] at heq
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa [measureReal_def, Complex.smul_re] using congrArg Complex.re heq
  exact ((ae_iff_measure_eq hs.nullMeasurableSet).2 hfull).mono fun z hz =>
    lt_of_le_of_ne z.1.property.1 (Ne.symm hz)

/-- Replace the power coordinate `u` by energy `-log u`, keeping the momentum. -/
def packetEnergyCoordinate (z : PacketPowerMomentum) :
    ℝ × EuclideanSpace ℝ (Fin 2) := (-Real.log (z.1 : ℝ), z.2)

private theorem measurable_packetEnergyCoordinate : Measurable packetEnergyCoordinate := by
  unfold packetEnergyCoordinate
  fun_prop

/-- Push the compact power coordinate to energy via `E = -log u`. -/
def packetEnergyMeasure (ρ : FiniteMeasure PacketPowerMomentum) :
    FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  ρ.map packetEnergyCoordinate

/-- The pushforward has nonnegative energy almost everywhere. -/
theorem ae_nonneg_packetEnergyMeasure (ρ : FiniteMeasure PacketPowerMomentum) :
    ∀ᵐ q ∂(packetEnergyMeasure ρ).toMeasure, 0 ≤ q.1 := by
  rw [packetEnergyMeasure, FiniteMeasure.toMeasure_map,
    ae_map_iff measurable_packetEnergyCoordinate.aemeasurable
      (measurableSet_le measurable_const measurable_fst)]
  exact ae_of_all _ fun z =>
    neg_nonneg.mpr (Real.log_nonpos z.1.property.1 z.1.property.2)

/-- Passing from the power coordinate to energy preserves the momentum marginal. -/
theorem packetEnergyMeasure_map_snd (ρ : FiniteMeasure PacketPowerMomentum) :
    (packetEnergyMeasure ρ).map Prod.snd = ρ.map Prod.snd := by
  apply FiniteMeasure.toMeasure_injective
  simp only [packetEnergyMeasure, FiniteMeasure.toMeasure_map]
  rw [Measure.map_map measurable_snd measurable_packetEnergyCoordinate]
  rfl

/-- The joint Fourier–Laplace kernel for energy and transverse momentum. -/
def packetEnergyFourierKernel (t : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp ((-(t * q.1) : ℝ) + Complex.I * (inner ℝ q.2 y : ℝ))

/-- The Fourier–Laplace transform of a joint energy and momentum measure. -/
def packetEnergyFourier (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ q, packetEnergyFourierKernel t y q ∂μ.toMeasure

/-- With positive power coordinate almost everywhere, its mixed transform is exactly
the Fourier–Laplace transform of the energy pushforward. -/
theorem packetEnergyFourier_packetEnergyMeasure_of_ae_pos
    (ρ : FiniteMeasure PacketPowerMomentum) (hρ : ∀ᵐ z ∂ρ.toMeasure, 0 < (z.1 : ℝ))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    packetEnergyFourier (packetEnergyMeasure ρ) t y = packetPowerFourier ρ t y := by
  have hkernel : Continuous (packetEnergyFourierKernel t y) := by
    unfold packetEnergyFourierKernel
    fun_prop
  rw [packetEnergyFourier, packetEnergyMeasure, FiniteMeasure.toMeasure_map,
    integral_map measurable_packetEnergyCoordinate.aemeasurable hkernel.aestronglyMeasurable,
    packetPowerFourier]
  apply integral_congr_ae
  filter_upwards [hρ] with z hz
  change Complex.exp ((-(t * -Real.log (z.1 : ℝ)) : ℝ) +
    Complex.I * (inner ℝ z.2 y : ℝ)) = _
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hz, mul_neg, neg_neg, mul_comm t]

/-- The energy pushforward represents the entire mixed transform when it is
right-continuous at zero time and zero momentum. -/
theorem packetEnergyFourier_packetEnergyMeasure (ρ : FiniteMeasure PacketPowerMomentum)
    (hρ : ContinuousWithinAt (fun t => packetPowerFourier ρ t 0) (Ici 0) 0)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    packetEnergyFourier (packetEnergyMeasure ρ) t y = packetPowerFourier ρ t y :=
  packetEnergyFourier_packetEnergyMeasure_of_ae_pos ρ
    (ae_pos_of_continuousWithinAt_packetPowerFourier ρ hρ) t y

/-- A limit of mixed transforms with a fixed momentum marginal and a continuous
zero-time trace has a joint finite energy and momentum representation. -/
theorem exists_joint_packet_energy_measure
    (ν : ℕ → FiniteMeasure PacketPowerMomentum) (ξ : FiniteMeasure (EuclideanSpace ℝ (Fin 2)))
    (hν : ∀ n, (ν n).map Prod.snd = ξ) (F : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : ∀ t, 0 ≤ t → ∀ y, Tendsto (fun n => packetPowerFourier (ν n) t y) atTop (𝓝 (F t y)))
    (hF₀ : ContinuousWithinAt (fun t => F t 0) (Ici 0) 0) :
    ∃ μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)),
      μ.map Prod.snd = ξ ∧ (∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) ∧
        ∀ t, 0 ≤ t → ∀ y, packetEnergyFourier μ t y = F t y := by
  obtain ⟨ρ, hξ, hρ⟩ := exists_joint_packet_measure ν ξ hν F hF
  have hc : ContinuousWithinAt (fun t => packetPowerFourier ρ t 0) (Ici 0) 0 :=
    hF₀.congr_of_mem (fun t ht => hρ t ht 0) le_rfl
  refine ⟨packetEnergyMeasure ρ, (packetEnergyMeasure_map_snd ρ).trans hξ,
    ae_nonneg_packetEnergyMeasure ρ, fun t ht y => ?_⟩
  exact (packetEnergyFourier_packetEnergyMeasure ρ hc t y).trans (hρ t ht y)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
