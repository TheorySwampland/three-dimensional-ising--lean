module

public import NonzeroQFT.SpectralSupport
public import NonzeroQFT.SpectralYukawaConvolution

/-! Recover the unregularized coordinate cone from the positive shell energy fibers. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open MeasureTheory Set

/-- The energy floor handles zero transverse coordinates. For every nonzero coordinate
the common Fourier disk need only exclude the open energy interval below its modulus. -/
theorem support_coordinateCone_of_fiberGaps
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2))} [SFinite μ]
    (hμ : ∀ᵐ q ∂μ, 0 ≤ q.1) {A : ℝ} (hA : 0 < A)
    (hgap : ∀ (m : ℝ), 0 < m → ∀ (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      p i ≠ 0 → (yukawaShellFiber μ m A p).support ⊆ Ici |p i|) :
    μ.support ⊆ coordinateSpectralCone := by
  apply support_coordinateCone_of_yukawa μ A
  intro m hm
  apply ae_conv_yukawaShellMeasure_of_ae_fiber μ hm hA isClosed_coordinateSpectralCone.measurableSet
  intro p
  apply ae_all_iff.mpr
  intro i
  by_cases hi : p i = 0
  · simpa only [hi, abs_zero] using
      (ae_yukawaShellFiber_energy_ge hμ hm A p).mono (fun _ hE => hm.le.trans hE)
  · exact Filter.mem_of_superset (Measure.support_mem_ae (μ := yukawaShellFiber μ m A p)) (hgap m hm p i hi)

end NonzeroQFT
end
