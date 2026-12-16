module

public import UniqueCFT.Lattice.Strip.Window.Core

/-! From strong words and exterior commutants to tests on the moving
finite tables. The norm of a real test is already detected on a single
spectator fiber. Thus strong recovery also supplies the bound used
when switching the finite-volume law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Matrix Kosaki Kosaki.Fiber PulseWord.Algebra QFTModel.Ising3D
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

theorem norm_le_fiber {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [Nonempty W]
    (X : Matrix U U ℝ) : ‖X‖ ≤ ‖act W X‖ := by
  classical
  rw [← l2_opNorm_toEuclideanCLM X]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let w := Classical.arbitrary W
  let i : EuclideanSpace ℝ U → FiberSpace W U :=
    fun a => PiLp.single 2 (β := fun _ : W => EuclideanSpace ℝ U) w a
  have hi (a : EuclideanSpace ℝ U) : ‖i a‖ = ‖a‖ := PiLp.norm_single _ _ _ _
  have hm : act W X (i v) = i (toEuclideanCLM (n := U) (𝕜 := ℝ) X v) := by
    apply PiLp.ext
    intro j
    by_cases hj : j = w <;> simp [act_apply, i, hj]
  have h := (act W X).le_opNorm (i v)
  rwa [hm, hi, hi] at h

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {ν : CriticalState} {P : ℕ → Pair}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

namespace Realization

-- Spaces of observations carry nested products of six pattern alphabets.
set_option synthInstance.maxSize 512

variable (L : Realization P ν μ E)

/-- Strong approximants to the real and imaginary parts of product
trials. The prescribed evaluations concern only fixed strong words. -/
def Interior (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ u : Trial A B, ∃ (Y Z : ∀ n, Matrix (Pattern (P n).first × Pattern (P n).second)
      (Pattern (P n).first × Pattern (P n).second) ℝ)
    (y z : E →L[ℝ] E) (d e : ℝ),
      StrongSquare L.model (StrongApproximation L.compare) Y y d ∧
      StrongSquare L.model (StrongApproximation L.compare) Z z e ∧
      DensityRecovery L.model (StrongApproximation L.compare) y (inner ℂ Ω (u.joint Ω)).re ∧
      d + e = ‖u.joint Ω‖ ^ 2 ∧
      ‖ContinuousLinearMap.adjoint y L.vacuum‖ ^ 2 +
        ‖ContinuousLinearMap.adjoint z L.vacuum‖ ^ 2 = ‖u.reference Ω‖ ^ 2

/-- Exterior words and a physical density approximation suffice on the
outer side. Localization only has to test the centralizer of these words. -/
def Exterior (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  (∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation L.model (StrongApproximation L.compare) δ)) ∧
  ∃ W : Set (E →L[ℝ] E), ExteriorWords L.compare W ∧ ∀ x ∈ Set.centralizer W,
    Nonempty (ComparisonWords L.model (StrongApproximation L.compare) x L.vacuum Ω A B)

theorem interior_trials (h : L.Interior Ω A B) :
    RecoversBounded L.table Ω A B := by
  intro u
  obtain ⟨Y, Z, y, z, d, e, hy, hz, hl, hd, hw⟩ := h u
  have hs := StrongApproximation.pair L.coupled.coupling.contractive
    L.coupled.coupling.asymptotic_inner
  refine ⟨Y, Z, ?_, ?_, hy.linear L.trace hs hl, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hy.strong.bounded
    exact ⟨B, fun n => (norm_le_fiber (Y n)).trans (hB n)⟩
  · obtain ⟨B, hB⟩ := hz.strong.bounded
    exact ⟨B, fun n => (norm_le_fiber (Z n)).trans (hB n)⟩
  · rw [← hd]
    exact (hy.domain L.trace hs).add (hz.domain L.trace hs)
  · rw [← hw]
    exact (hy.range hs L.strong_vacuum).add (hz.range hs L.strong_vacuum)

theorem exterior_trials (h : L.Exterior Ω A B) :
    OuterTrials L.table Ω A B := by
  let : TopologicalSpace.SeparableSpace E := L.separable
  obtain ⟨ha, W, hw, hc⟩ := h
  exact OuterTrials.of_commutant L.trace L.coupled.coupling.contractive
    L.coupled.coupling.asymptotic_inner L.strong_vacuum ha hw hc

end Realization

end UniqueCFT.StripWindow
end
