module

public import UniqueCFT.Lattice.Loop.Time
public import UniqueCFT.Selection.Loop.Anchor

/-! Uniform coefficients on a fixed physical angle band. The entropy
state is the critical Ising plane. All geometric comparisons are made
under the same normalized radius test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy.Sweep Selection.Loop UniqueCFT.Geometry MeasureTheory Filter Set QFTModel.Ising3D

variable {Ω X : Type*} [MeasurableSpace Ω]

/-- First test the physical radius pair, then smooth in time. -/
def loopPotential (α : ℝ) (μ : Measure Ω) (q : ℝ → ℝ → Ω → SingleWing X)
    (t β : ℝ) : ℝ := smooth α (rawPotential μ (q β)) t

/-- The work on the active side includes division by the contact angle. -/
def loopWork (α : ℝ) (μ : Measure Ω) (q : ℝ → ℝ → Ω → SingleWing X)
    (t β : ℝ) : ℝ := smooth α (rawWork μ (q β)) t

theorem loopWork_nonneg {α : ℝ} (hα : 0 < α) (μ : Measure Ω)
    (q : ℝ → ℝ → Ω → SingleWing X) (t β : ℝ) :
    0 ≤ loopWork α μ q t β :=
  smooth_nonneg hα (work_nonneg μ (q β)) t

/-- Fixed-angle estimate on an arbitrary angle law. The exceptional
angles may be chosen independently of the time variable. -/
theorem planeLoop_upper (ν : CriticalState) {α a c E D J L N : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ → ℝ → Ω → SingleWing X}
    {σ : Measure ℝ} (hα : 0 < α) (hc : FixedCost a c E D L)
    (h : ∀ᵐ β ∂σ, FixedAngle μ (q β) (planeEntropy ν) a c E D J L N α) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ᵐ β ∂σ, ∀ t : ℝ,
      loopPotential α μ q t β ≤ A + B * smooth α (straightLog (planeEntropy ν)) t +
        12 * Real.pi * loopWork α μ q t β := by
  obtain ⟨K, U, hs⟩ := planeLogEstimate ν
  exact ⟨constant K E J N, coefficient a c E D L α, hc.coefficient_nonneg α,
    h.mono fun _ hβ t => hβ.upper hc hs hα t⟩

/-- Form for integration against the fixed angular density. -/
theorem planeLoop_band (ν : CriticalState) {α a c E D J L N ε : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ → ℝ → Ω → SingleWing X}
    (hα : 0 < α) (hc : FixedCost a c E D L)
    (h : ∀ᵐ β ∂volume.restrict (Icc (ε / 4) ε),
      FixedAngle μ (q β) (planeEntropy ν) a c E D J L N α) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ∀ᵐ β ∂volume.restrict (Icc (ε / 4) ε),
      loopPotential α μ q t β ≤ A + B * smooth α (straightLog (planeEntropy ν)) t +
        12 * Real.pi * loopWork α μ q t β := by
  obtain ⟨A, B, hb, hu⟩ := planeLoop_upper ν hα hc h
  exact ⟨A, B, hb, Eventually.of_forall fun t => hu.mono fun _ hβ => hβ t⟩

end UniqueCFT
end
