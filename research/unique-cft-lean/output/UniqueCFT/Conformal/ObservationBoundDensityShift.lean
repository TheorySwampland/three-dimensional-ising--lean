module

public import UniqueCFT.Conformal.ObservationBoundDensityModel

/-! Closing the two likelihood bounds on the aligned sample. Estimates
for the reference observation come from the full-mask deformation bound,
leaving just one scalar log increment under each shifted input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s} (e : G.Report)
    {B C A κ c₀ : ℝ}

/-- The comparison at a shifted input, on the original sample space. -/
def ShiftBound (j : Fin 3) (B : ℝ) : Prop :=
  LimL2Bound atTop e.sampleMeasure
    (fun n x => Real.log (e.density n j (e.observation n j x)) -
      Real.log (e.density n 0 (e.observation n j x)))
    (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ))

variable {e} {D : e.Logs} {j : Fin 3}

private theorem signed_sq (h : ℝ) (hj : j ≠ 0) : signedStep h j ^ 2 = h ^ 2 := by
  fin_cases j <;> simp_all [signedStep]

/-- For a shifted input no masked or local-chart estimates are needed. -/
theorem ShiftBound.of_patches (hj : j ≠ 0)
    {ℓ : ∀ n, Point 2 → e.Sample n → ℝ}
    (hp : FullLogPatches s G.K atTop e.sampleMeasure ℓ C A κ)
    (hA : 0 ≤ A) (hB : C * A ≤ B) (hs : 4 * (s.h * s.L) * s.N ≤ κ)
    (he : ∀ᶠ n in atTop, ℓ n (timeParameter (signedStep s.h j)) - ℓ n 0 =ᵐ[e.sampleMeasure n]
      fun x => Real.log (e.density n j (e.observation n j x)) -
        Real.log (e.density n 0 (e.observation n j x))) :
    e.ShiftBound j B := by
  have hb := (timeParameter_sq _).trans (signed_sq s.h hj)
  have hr := MaskedLog.parameter_mem_ball (le_refl (2 * (s.h * s.L))) hb
  have h₀ : QuantumFieldTheory.radius (0 : Point 2) ≤ 2 * (s.h * s.L) / s.L := by
    have hpos : 0 ≤ 2 * (s.h * s.L) / s.L := (Real.sqrt_nonneg _).trans hr
    simpa [QuantumFieldTheory.radius] using hpos
  have hbr : QuantumFieldTheory.radius (timeParameter (signedStep s.h j)) = s.h :=
    (sq_eq_sq₀ (Real.sqrt_nonneg _) s.hh.le).mp ((radius_sq _).trans hb)
  have hd := hp.deformation hA hB G.radius hs _ 0 hr h₀
  rw [sub_zero, hbr] at hd
  exact hd.congr he

/-- The reference-side estimate is reused from the masked deformation.
The shifted-side estimate descends along the signed observation map. -/
theorem FullModel.logControl_of_shift (h : e.FullModel D)
    (hd : MaskedLog.Deformation s atTop e.sampleMeasure D C c₀)
    (hc : 2 * (s.h * s.L) ≤ c₀) (hB : C ≤ B) (hj : j ≠ 0) (hs : e.ShiftBound j B) :
    e.LogControl j B := by
  refine ⟨h.base_bound hd hc hB j (signed_sq _ hj), ?_⟩
  refine LimL2Bound.of_comp (Y := fun n => e.observation n j) hs
    (Eventually.of_forall fun n => e.measurePreserving_observation n j) ?_
  exact Eventually.of_forall fun n =>
    (((e.isDensity n j).integrable.aemeasurable.log).sub
      (e.isDensity n 0).integrable.aemeasurable.log).mono_ac (withDensity_absolutelyContinuous _ _)

/-- All density inputs to the grid witness, for an actual aligned spin
sample and the two original parameters. -/
theorem limDensity_of_shifts (e : G.Report) {D : e.Logs} {kernel : CorrelationKernel}
    (hK : RepresentsSeparatedMoments μ kernel) (hm : e.FullModel D)
    (hd : MaskedLog.Deformation s atTop e.sampleMeasure D C c₀)
    (hc : 2 * (s.h * s.L) ≤ c₀) (hB : C ≤ B)
    (hp : e.ShiftBound 1 B) (hn : e.ShiftBound 2 B) :
    MaskedContrast.LimDensity s atTop e.sampleMeasure (fun n => (D n).contrast (timeParameter s.h))
      (fun n => stdGaussian (e.family n).span) (fun n => e.density n 0)
      (fun n => e.density n 1) (fun n => e.density n 2) e.readout (fun n => e.observation n 0)
      B (observationAttenuation Δ (testVariance f) s.N * cosineVariation Δ μ f s.h) :=
  e.limDensity hK hm (hm.logControl_of_shift hd hc hB (by decide) hp)
    (hm.logControl_of_shift hd hc hB (by decide) hn)

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
