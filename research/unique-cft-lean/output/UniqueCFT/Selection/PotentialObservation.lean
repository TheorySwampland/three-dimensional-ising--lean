module

public import UniqueCFT.Selection.PotentialMotion
public import UniqueCFT.Selection.PotentialBudget
public import UniqueCFT.Selection.PotentialExperiment
public import UniqueCFT.Selection.PotentialRange

/-! The physical endpoint test supplied by a moving angular profile.
This is the interface to the measured loop experiment. The transfer
errors and identification of fixed-angle observables are independent
geometric inputs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set UniqueCFT.Geometry
open scoped Topology

variable {P : AngularProfile} {T k : ℕ → ℕ} {A q B : ℝ} {t r : ℕ → ℝ}
  {φ : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {β : Ω → ℝ}

/-- The compact physical test approximates the moving value even when
the absolute value of the potential has no limit. -/
theorem MovingControl.test (h : MovingControl P T A q) (hk : Tendsto k atTop atTop)
    (ht : QuietSequence P.table T motionWindow k t) (hr : Tendsto r atTop (𝓝 0))
    (hs : QuietSlices P.α P.a P.b P.raw T r)
    (hφ : TimeTest φ) (hχ : LabelTest χ P.a P.b B)
    (hβ : Measurable β) (hw : ∀ᵐ w ∂μ, β w ∈ Icc (1 / 4 : ℝ) (1 / 3)) :
    Tendsto (fun ij => radiusTest P.a P.b φ χ
      (physicalAngle μ β P.U (P.scale ij.1)) (t ij.2) - endpointSample P.table k t ij)
      iteratedTail (𝓝 0) := by
  refine h.aperture.angular_test (ε := P.scale) (ρ := P.ρ) (U := P.U) h.potential hk ht
    hφ hχ P.kernel hr (Eventually.of_forall P.data) hs P.density P.bounds.measurable
    hβ hw P.small ?_ ?_
  · exact Eventually.of_forall fun i => P.bounds.mono.mono fun _ hz =>
      hz.mono (Ioc_subset_Ioc le_rfl (P.admissible i).2)
  · exact Eventually.of_forall fun i =>
      P.bounds.integrable P.density P.measurable (P.admissible i)

/-- The test field of the physical loop experiment. The only matching
condition compares the unsmoothed half-potential at the actual sampled
radii and angle. -/
theorem MovingControl.loop_test (h : MovingControl P T A q) (hk : Tendsto k atTop atTop)
    (ht : QuietSequence P.table T motionWindow k t) (hr : Tendsto r atTop (𝓝 0))
    (hs : QuietSlices P.α P.a P.b P.raw T r)
    (hd : PhysicalDensity φ χ P.a P.b B)
    (hβ : Measurable β) (hw : ∀ᵐ w ∂μ, β w ∈ Icc (1 / 4 : ℝ) (1 / 3))
    {p : ℕ × ℕ → ((ℝ × ℝ) × ℝ) × Ω → LoopMeasurement} {m : ℕ × ℕ → LoopReading}
    (hp : ∀ᶠ ij in iteratedTail, LoopTest (physicalLaw P.a P.b φ χ (t ij.2) μ)
      (fun z => (p ij z).read) (m ij))
    (hu : ∀ᶠ ij in iteratedTail, ∀ᵐ z ∂physicalLaw P.a P.b φ χ (t ij.2) μ,
      (p ij z).read.potential / 2 = P.U (logRadii z.1) (P.scale ij.1 * β z.2)) :
    Tendsto (fun ij => (∫ z, ((p ij z).bR + (p ij z).bx) / 2 +
      Real.pi * ((p ij z).R + 2 * (p ij z).r + (p ij z).R) * (p ij z).outer
        ∂physicalLaw P.a P.b φ χ (t ij.2) μ) - endpointSample P.table k t ij)
      iteratedTail (𝓝 0) :=
  hd.loop_test (μ := μ) (β := β) (U := P.U) (l := iteratedTail)
    (t := fun ij => t ij.2) (η := fun ij => P.scale ij.1)
    (M := endpointSample P.table k t) (p := p) (q := m) hp hu
    (h.test (μ := μ) (β := β) (r := r) hk ht hr hs hd.time hd.label hβ hw)

end UniqueCFT.Selection
end
