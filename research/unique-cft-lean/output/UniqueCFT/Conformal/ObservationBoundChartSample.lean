module

public import UniqueCFT.Conformal.ObservationBoundChartMap
public import UniqueCFT.Conformal.ObservationBoundSignalTensor
import UniqueCFT.Lattice.Even.Readout

/-! The finite observation tensor is the normalized sampled lattice
correlation on the physical window. The identity is almost everywhere
in the insertion positions and pointwise in the choice of mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling Sampling Overlap

variable {ν : CriticalState} {p : NormalizationTest} {a Δ : ℝ} {S : Finset Site}
    {ρ : Measure (Point 2)} [IsFiniteMeasure ρ]

/-- Pass the almost-everywhere representative of a finite-pattern
profile to a product of insertions under the full spin law. -/
theorem weightedMoment_sampledChartKernel (P : Grid a) (z b : Point 2) (dose : Point 2 → ℝ)
    (hm : Measurable dose) (ξ : Pattern S → Point 2 → ℝ) (hξ : ∀ t, Measurable (ξ t))
    (h : ∀ σ, ξ (pattern S σ) =ᵐ[ρ] fun x =>
      (normalization ν p a)⁻¹ * (dose x * centeredDenom z b x ^ (-Δ)) *
        spinValue σ (P.site (centeredMap z b x))) (k : ℕ) :
    (fun x : Config 2 k => weightedMoment (mass ν S) 1 ξ x)
      =ᵐ[Measure.pi (fun _ => ρ)] sampledChartKernel ν p P dose Δ z b k := by
  let w := fun x => dose x * centeredDenom z b x ^ (-Δ)
  let u := fun x => P.site (centeredMap z b x)
  have hw : Measurable w := by
    have hd : Measurable (centeredDenom z b) := by
      unfold centeredDenom specialDenom sqLength dotProduct
      fun_prop
    exact hm.mul (hd.pow_const _)
  have hu : Measurable u := P.measurable.comp (show Measurable (centeredMap z b) by
    unfold centeredMap specialMap specialDenom sqLength dotProduct
    fun_prop)
  have hmξ : Measurable (fun q : Point 2 × Pattern S => ξ q.2 q.1) :=
    measurable_from_prod_countable_left hξ
  have hh : ∀ᵐ x ∂ρ, ∀ᵐ σ ∂ν.val.toMeasure,
      ξ (pattern S σ) x = (normalization ν p a)⁻¹ * w x * spinValue σ (u x) := by
    refine (Measure.ae_ae_comm ?_).mp (Eventually.of_forall h)
    exact measurableSet_eq_fun
      (hmξ.comp (measurable_snd.prodMk ((measurable_pattern S).comp measurable_fst)))
      ((measurable_const.mul (hw.comp measurable_snd)).mul
        (spin_measurable.comp (measurable_fst.prodMk (hu.comp measurable_snd))))
  have hall : ∀ᵐ x : Config 2 k ∂Measure.pi (fun _ => ρ), ∀ i, ∀ᵐ σ ∂ν.val.toMeasure,
      ξ (pattern S σ) (x i) = (normalization ν p a)⁻¹ * w (x i) * spinValue σ (u (x i)) :=
    ae_all_iff.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => ρ) (i := i)).eventually hh
  filter_upwards [hall] with x hx
  have hp := measurePreserving_pattern ν S
  have he : weightedMoment (mass ν S) 1 ξ x =
      ∫ σ, ∏ i, ξ (pattern S σ) (x i) ∂ν.val.toMeasure := by
    have ht : Measurable (fun t => ∏ i, ξ t (x i)) := measurable_of_finite _
    rw [← integral_map hp.aemeasurable ht.aestronglyMeasurable, hp.map_eq,
      integral_finiteLaw (mass_nonneg ν _)]
    simp [weightedMoment]
  have he' : (∫ σ, ∏ i, ξ (pattern S σ) (x i) ∂ν.val.toMeasure) =
      ∫ σ, ∏ i, (normalization ν p a)⁻¹ * w (x i) * spinValue σ (u (x i)) ∂ν.val.toMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hx] with σ hσ
    exact Finset.prod_congr rfl fun i _ => hσ i
  rw [he, he']
  simp only [sampledChartKernel, spinMomentDensity, Finset.prod_mul_distrib, Fin.prod_const,
    integral_const_mul, inv_pow, div_eq_mul_inv, u, w, Function.comp_apply]
  ring

end UniqueCFT.Observation.Spin
end
