module

public import UniqueCFT.Geometry.ArcSine
public import UniqueCFT.Geometry.LoopTransfer

/-! Tested sine replacement, deduced from the straight sweep and wedge
errors, local graph transfer, and the work of the discarded arc tail. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} {μ : ι → Measure Ω}

/-- An integrable error with vanishing signed test. -/
structure TestedNull (l : Filter ι) (μ : ι → Measure Ω) (f : ι → Ω → ℝ) : Prop where
  finite : ∀ᶠ i in l, Integrable (f i) (μ i)
  small : TestedError l μ f

namespace TestedNull

variable {f g c : ι → Ω → ℝ}

theorem add (hf : TestedNull l μ f) (hg : TestedNull l μ g) :
    TestedNull l μ (fun i u => f i u + g i u) := by
  refine ⟨(hf.finite.and hg.finite).mono fun _ h => h.1.add h.2, ?_⟩
  have h := Tendsto.add hf.small hg.small
  rw [zero_add] at h
  exact h.congr' ((hf.finite.and hg.finite).mono fun _ hi => (integral_add hi.1 hi.2).symm)

theorem sub (hf : TestedNull l μ f) (hg : TestedNull l μ g) :
    TestedNull l μ (fun i u => f i u - g i u) := by
  refine ⟨(hf.finite.and hg.finite).mono fun _ h => h.1.sub h.2, ?_⟩
  have h := Tendsto.sub hf.small hg.small
  rw [sub_zero] at h
  exact h.congr' ((hf.finite.and hg.finite).mono fun _ hi => (integral_sub hi.1 hi.2).symm)

theorem of_bound (hc : TestedNull l μ c) (hg : ∀ᶠ i in l, Integrable (g i) (μ i))
    (hb : ∀ᶠ i in l, ∀ᵐ u ∂μ i, |g i u| ≤ c i u) : TestedNull l μ g := by
  refine ⟨hg, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hc.small
  filter_upwards [hc.finite, hb] with i hi h
  exact norm_integral_le_of_norm_le hi (h.mono fun _ hu => by rwa [Real.norm_eq_abs])

theorem approx (hf : TestedNull l μ f) (hc : TestedNull l μ c)
    (hg : ∀ᶠ i in l, Integrable (g i) (μ i))
    (hb : ∀ᶠ i in l, ∀ᵐ u ∂μ i, |f i u - g i u| ≤ c i u) :
    TestedNull l μ g := by
  have h := hc.of_bound ((hf.finite.and hg).mono fun _ hi => hi.1.sub hi.2) hb
  simpa only [Pi.sub_apply, sub_sub_cancel] using hf.sub h

end TestedNull

/-- The three graph-independent inputs for (88), shared across all
uses of this reference, including both scales of the repair. -/
structure SineControl (l : Filter ι) (μ : ι → Measure Ω) (s : ι → Ω → SineReference) : Prop where
  wedge : TestedNull l μ (fun i u => (s i u).wedge)
  sweep : TestedNull l μ (fun i u => (s i u).sweep)
  work : TestedNull l μ (fun i u => (s i u).cost)

/-- The additional input is the local change of graph in a sine test.
Both signs of a contact use the same argument, after complementing
the negative arc and reading its physical radius as a positive number. -/
theorem SineControl.replace {s : ι → Ω → SineReference} {g f : ι → Ω → ℝ}
    (h : SineControl l μ s)
    (ht : TestedNull l μ (fun i u => g i u - (s i u).excess))
    (hf : ∀ᶠ i in l, Integrable (fun u => g i u - f i u) (μ i))
    (he : ∀ᶠ i in l, ∀ᵐ u ∂μ i, f i u = (s i u).full) :
    TestedError l μ (fun i u => g i u - f i u) := by
  apply TestedNull.small
  apply (ht.add (h.wedge.sub h.sweep)).approx h.work hf
  filter_upwards [he] with i hi
  filter_upwards [hi] with u hu
  rw [hu]
  convert (s i u).bound using 2
  ring

end UniqueCFT.Geometry
end
