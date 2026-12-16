module

public import UniqueCFT.Model.Loop
public import UniqueCFT.Model.Equality
public import UniqueCFT.Lattice.Loop.Band
public import UniqueCFT.Selection.PotentialProbe

/-! Selection criterion for the entropy profile on the critical Ising
plane. The same angular work enters the fixed-band upper comparison,
the radius estimate and the physical endpoint test. The physical test
for the endpoint need not be the one used to bound a coarse table.
Fixedness, rigidity and geometric recovery remain separate inputs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter Selection Entropy.Sweep
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

/-- Lattice and geometric estimates used before any equality state
has been selected. The upper comparison only uses one sufficiently
fine member of the family of anchored bands. -/
structure AngularSelection (ν : CriticalState) where
  P : AngularProfile
  T : ℕ → ℕ
  I : ℝ → ℝ → ℝ → ℝ
  law : P.U = loopProfile (planeEntropy ν) I
  density : P.ρ = powerDensity P.p
  A : ℝ
  q : ℝ
  motion : MovingControl P T A q
  Z : ℕ → MotionPoint → ℝ
  c : ℝ
  work : WorkControl P T A q c Z
  S : ℕ → ℝ → ℝ
  e : ℕ → ℝ
  w : ℕ → ℝ
  X : ℝ
  Y : ℝ
  energy : SliceEnergy P T (fun i t => workAverage P.α P.a P.b P.p t (Z i)) S e w X Y
  shift : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ∀ t : ℝ, (T i : ℝ) + 1 ≤ t →
    ∀ s ∈ Set.Icc (-1 : ℝ) 1, S i (t + s) ≤ D * S i t
  χ : ℝ × ℝ → ℝ
  B : ℝ
  labels : LabelTest χ P.a P.b B
  nonneg : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z
  band : ∃ᶠ i in atTop, Nonempty (AnchoredBand ν P I χ (Z i) i)

namespace AngularSelection

variable {ν : CriticalState} (h : AngularSelection ν) {p : NormalizationTest}

/-- The profiles approached along late times with vanishing derivative. -/
def equality (p : NormalizationTest) : Set LawProfile :=
  equalitySet (magneticOrbit ν p) h.P.table h.T

theorem cofinal : ∀ᶠ i in atTop, CofinalBound (sample (h.P.table i)) :=
  h.motion.cofinal_of_energy_band ν h.law h.density h.labels h.nonneg h.energy h.work h.band

/-- A sequence of actual lattice spacings realizes an equality law. -/
theorem tangent (p : NormalizationTest) :
    ∃ (a : ℕ → ℝ) (μ : FieldLaw), IsSubsequentialScalingLimit ν p a μ ∧
      lawProfile μ ∈ h.equality p :=
  equality_tangent ν p h.motion.potential h.cofinal

/-- The fixedness input alone already implies existence of a
scale-covariant, non-Gaussian quantum field tangent. -/
theorem scale_tangent (hf : FixedOn p (h.equality p)) :
    ∃ (μ : FieldLaw) (Δ : ℝ), IsSubsequentialQFTLimit ν μ ∧
      IsScaleCovariant μ Δ ∧ 1 / 2 < Δ ∧ Δ < 3 / 4 ∧ lawProfile μ ∈ h.equality p :=
  scale_tangent_of_potential h.motion.potential h.cofinal hf

variable {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe h.P Ω)

/-- An agreement of measured experiments at a common limit gives the
comparison required for the no-excursion argument. -/
theorem loops (he : Q.Comparison (magneticOrbit ν p) h.T h.Z) :
    LoopComparison (magneticOrbit ν p) h.P.table h.T motionWindow := by
  obtain ⟨D, hD, hd⟩ := h.shift
  obtain ⟨r, hr, hs⟩ := h.energy.quiet hD hd
  exact Q.loops h.motion h.work hr hs he

/-- Full positive-real mesh convergence, with the limiting law in the
same equality set used for the fixedness argument. -/
theorem full (hf : FixedOn p (h.equality p))
    (hl : LocalRigidity (magneticOrbit ν p) (h.equality p))
    (he : Q.Comparison (magneticOrbit ν p) h.T h.Z) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ ∧ lawProfile μ ∈ h.equality p :=
  full_limit_of_loops h.motion.potential h.cofinal hf hl (h.loops Q he)

end AngularSelection
end UniqueCFT
end
