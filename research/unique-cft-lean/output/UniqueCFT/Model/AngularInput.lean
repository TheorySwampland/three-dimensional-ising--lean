module

public import UniqueCFT.Model.AngularSelection
public import UniqueCFT.Lattice.Loop.Profile
public import UniqueCFT.Lattice.FiniteArm.Reserve
public import UniqueCFT.Selection.PotentialCombine

/-! Inputs to the angular selection criterion on the critical plane.
The two measured slopes are the retained lattice mask and the full strip
reading. The common envelope is the true unit-length lattice secant.
All thresholds, derivative budgets and the compact testing error are
then obtained from these inputs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter Set Selection Selection.FiniteArm Selection.Loop
open Entropy.Sweep QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

/-- Choose the normalized power law with the smooth upper cutoff.
The remaining profile data come from the critical plane. -/
def planePowerProfile (ν : CriticalState) {I : ℝ → ℝ → ℝ → ℝ} {η C a b α v p : ℝ}
    (hf : ForceControl I η C) (hab : a < b) (hα : 0 < α) (hv : 0 < v) (hp : 0 < p) :
    AngularProfile :=
  planeAngularProfile ν hf hab hα hv (powerDensity.angleDensity hp) (powerDensity.measurable p)

/-- Physical inputs before the common time threshold is chosen.
The error coefficient and exponent for a single radius derivative may
differ from those of the joint movement. -/
structure AngularInput (ν : CriticalState) (P : AngularProfile) (I : ℝ → ℝ → ℝ → ℝ)
    (Z : ℕ → MotionPoint → ℝ) where
  exponent : P.p ≤ 1 / 2
  reserve : ℝ
  residual : ℝ → ℝ → ℝ
  coefficient : ℝ
  stripBound : ℝ
  cost : ℝ
  gain : ℝ
  decay : ℝ
  transport : Transport P (retainedReading ν P.α P.p reserve) (pairReading ν P.α)
    (armReading ν P.α 1) residual coefficient stripBound cost gain decay
  partialCost : ℝ
  partialDecay : ℝ
  partials : PartialTransport P (retainedReading ν P.α P.p reserve)
    (pairReading ν P.α) (armReading ν P.α 1) partialCost partialDecay
  lower : ∃ δ A : ℝ, 0 < δ ∧ δ ≤ decay ∧ 0 ≤ A ∧
    LateLower (fun ε t => retainedReading ν P.α P.p reserve ε t - pairReading ν P.α t)
      P.η A δ
  work : WorkPart P residual Z
  band : ∃ (χ : ℝ × ℝ → ℝ) (B : ℝ), LabelTest χ P.a P.b B ∧
    (∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z) ∧
      ∃ᶠ i in atTop, Nonempty (AnchoredBand ν P I χ (Z i) i)

namespace AngularInput

variable {ν : CriticalState} {P : AngularProfile} {I : ℝ → ℝ → ℝ → ℝ}
  {Z : ℕ → MotionPoint → ℝ}

/-- Recover the abstract selection controls from the actual lattice
readings. The unit-shift bound for the smoothed finite arm follows from
the true straight-contact envelope. -/
theorem selection (h : AngularInput ν P I Z)
    (hu : P.U = loopProfile (planeEntropy ν) I) (hρ : P.ρ = powerDensity P.p) :
    ∃ a : AngularSelection ν, a.P = P ∧ a.Z = Z := by
  obtain ⟨δ, C, hδ, hδ', hC, hl⟩ := h.lower
  have hn (t : ℝ) : 0 ≤ latticeSecant ν 1 t := (latticeSecant.bounds ν zero_lt_one t).1
  have hj (t : ℝ) : 0 ≤ armReading ν P.α 1 t := smooth_nonneg P.kernel hn t
  obtain ⟨T, A, q, X, Y, hm, hz, he⟩ :=
    h.transport.controls h.partials hl h.work hρ h.exponent hj hC hδ hδ'
  obtain ⟨χ, B, hc, hp, hb⟩ := h.band
  refine ⟨{ P := P
            T := T
            I := I
            law := hu
            density := hρ
            A := A
            q := q
            motion := hm
            Z := Z
            c := h.gain
            work := hz
            S := fun _ => armReading ν P.α 1
            e := fun i => Real.pi / 2 * (C * P.scale i ^ δ)
            w := fun i => h.partialCost * P.scale i ^ h.partialDecay
            X := X
            Y := Y
            energy := he
            shift := ?_
            χ := χ
            B := B
            labels := hc
            nonneg := hp
            band := hb }, rfl, rfl⟩
  refine ⟨Real.exp (P.α * 1), (Real.exp_pos _).le,
    Eventually.of_forall fun _ t _ s hs => ?_⟩
  exact (latticeSecant.weighted ν P.kernel zero_lt_one t).shift_le P.kernel
    (latticeSecant.measurable ν zero_le_one) hn (abs_le.mpr hs)

/-- For the canonical plane profile the two representation identities
hold by construction. -/
theorem plane {η C a b α v p : ℝ} {hf : ForceControl I η C}
    {hab : a < b} {hα : 0 < α} {hv : 0 < v} {hp : 0 < p}
    (h : AngularInput ν (planePowerProfile ν hf hab hα hv hp) I Z) :
    ∃ s : AngularSelection ν, s.P = planePowerProfile ν hf hab hα hv hp ∧ s.Z = Z :=
  h.selection rfl rfl

/-- The physical estimates already produce an actual equality law.
No state identification, fixed-angle transfer, or rigidity is used. -/
theorem tangent {η C a b α v p : ℝ} {hf : ForceControl I η C}
    {hab : a < b} {hα : 0 < α} {hv : 0 < v} {hp : 0 < p}
    (h : AngularInput ν (planePowerProfile ν hf hab hα hv hp) I Z)
    (n : NormalizationTest) :
    ∃ (T : ℕ → ℕ) (u : ℕ → ℝ) (μ : FieldLaw), IsSubsequentialScalingLimit ν n u μ ∧
      lawProfile μ ∈ equalitySet (magneticOrbit ν n)
        (planePowerProfile ν hf hab hα hv hp).table T := by
  obtain ⟨s, hs, _⟩ := h.plane
  obtain ⟨u, μ, hu, he⟩ := s.tangent n
  refine ⟨s.T, u, μ, hu, ?_⟩
  rw [← hs]
  exact he

end AngularInput
end UniqueCFT
end
