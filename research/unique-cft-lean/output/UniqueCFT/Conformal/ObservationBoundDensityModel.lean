module

public import UniqueCFT.Conformal.ObservationBoundDensityLimit

/-! An aligned model at every deterministic mask. The input is held
fixed at the critical reference signal while the likelihood uses any of
the three parameter values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s} (e : G.Report)

/-- The actual log models encountered in the switching order. The
microscopic threshold may depend on the mask and parameter sign. -/
def MaskModel (D : e.Logs) : Prop :=
  ∀ (j : Fin 3) (S : Finset ↥(grid G.N G.K)), ∀ᶠ n in atTop,
    (D n).full ((gridMask G.N G.M G.K).region S) (timeParameter (signedStep s.h j))
      =ᵐ[e.sampleMeasure n] fun x => Real.log (e.density n j (e.maskedInput n S 0 x))

/-- Pointwise identification, useful when conditioning on an arbitrary
spin sample, even outside a full-measure set for the spin law. -/
def ExactMaskModel (D : e.Logs) : Prop :=
  ∀ (j : Fin 3) (S : Finset ↥(grid G.N G.K)) (n : ℕ),
    (D n).full ((gridMask G.N G.M G.K).region S) (timeParameter (signedStep s.h j)) =
      fun x => Real.log (e.density n j (e.maskedInput n S 0 x))

variable {e} {D : e.Logs}

theorem ExactMaskModel.maskModel (h : e.ExactMaskModel D) : e.MaskModel D :=
  fun j S => Eventually.of_forall fun n => Filter.EventuallyEq.of_eq (h j S n)

theorem ExactMaskModel.boundary_eq (h : e.ExactMaskModel D) (j : Fin 3) (n : ℕ) :
    (D n).full (gridMask G.N G.M G.K).boundary (timeParameter (signedStep s.h j)) =
      fun x => Real.log (e.density n j (e.maskedInput n ∅ 0 x)) := by
  simpa only [Mask.region_empty] using h j ∅ n

theorem ExactMaskModel.contrast_eq (h : e.ExactMaskModel D)
    (S : Finset ↥(grid G.N G.K)) (n : ℕ) :
    ((D n).contrast (timeParameter s.h)).full ((gridMask G.N G.M G.K).region S) = fun x =>
      Real.log (e.density n 1 (e.maskedInput n S 0 x)) -
      Real.log (e.density n 2 (e.maskedInput n S 0 x)) := by
  have hn := h 2 S n
  rw [show timeParameter (signedStep s.h 2) = -timeParameter s.h by
    change timeParameter (-s.h) = _
    rw [timeParameter, timeParameter, neg_smul]] at hn
  have hp := h 1 S n
  rw [show timeParameter (signedStep s.h 1) = timeParameter s.h by rfl] at hp
  funext x
  simp only [MaskedLog.contrast, hp, hn, Pi.sub_apply]

theorem ExactMaskModel.boundary_contrast_eq (h : e.ExactMaskModel D) (n : ℕ) :
    ((D n).contrast (timeParameter s.h)).full (gridMask G.N G.M G.K).boundary = fun x =>
      Real.log (e.density n 1 (e.maskedInput n ∅ 0 x)) -
      Real.log (e.density n 2 (e.maskedInput n ∅ 0 x)) := by
  simpa only [Mask.region_empty] using h.contrast_eq ∅ n

theorem MaskModel.fullModel (h : e.MaskModel D) : e.FullModel D := by
  intro j
  simpa only [gridMask_univ G.N_pos] using h j Finset.univ

theorem MaskModel.boundary (h : e.MaskModel D) (j : Fin 3) :
    ∀ᶠ n in atTop, (D n).full (gridMask G.N G.M G.K).boundary (timeParameter (signedStep s.h j))
      =ᵐ[e.sampleMeasure n] fun x => Real.log (e.density n j (e.maskedInput n ∅ 0 x)) := by
  simpa only [Mask.region_empty] using h j ∅

/-- The single masked report shared by both likelihoods is explicit. -/
theorem MaskModel.contrast (h : e.MaskModel D) (S : Finset ↥(grid G.N G.K)) :
    ∀ᶠ n in atTop, ((D n).contrast (timeParameter s.h)).full ((gridMask G.N G.M G.K).region S)
      =ᵐ[e.sampleMeasure n] fun x =>
      Real.log (e.density n 1 (e.maskedInput n S 0 x)) -
      Real.log (e.density n 2 (e.maskedInput n S 0 x)) := by
  filter_upwards [h 1 S, h 2 S] with n h₁ h₂
  have hn : timeParameter (signedStep s.h 2) = -timeParameter s.h := by
    change timeParameter (-s.h) = _
    rw [timeParameter, timeParameter, neg_smul]
  rw [hn] at h₂
  exact h₁.sub h₂

theorem MaskModel.boundary_contrast (h : e.MaskModel D) :
    ∀ᶠ n in atTop, ((D n).contrast (timeParameter s.h)).full (gridMask G.N G.M G.K).boundary
      =ᵐ[e.sampleMeasure n] fun x =>
      Real.log (e.density n 1 (e.maskedInput n ∅ 0 x)) -
      Real.log (e.density n 2 (e.maskedInput n ∅ 0 x)) := by
  simpa only [Mask.region_empty] using h.contrast ∅

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
