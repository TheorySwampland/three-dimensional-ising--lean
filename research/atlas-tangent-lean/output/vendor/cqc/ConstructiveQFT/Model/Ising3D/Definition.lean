module

public import ConstructiveQFT.OsterwalderSchraderAxiom.LinearGrowth
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The critical zero-field Gibbs state of the cubic Ising model, its smeared spin field
and the two modes of convergence shared by Atlas problems 13 and 89. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction

noncomputable section

/-- Sites of the unit cubic lattice. -/
abbrev Site : Type := Fin 3 → ℤ

/-- Cubic box with coordinates between −r and r, endpoints included. -/
def box (r : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r

/-- A spin assignment on the sites of a finite box. -/
abbrev BoxConfig (r : ℕ) : Type := ↥(box r) → Bool

/-- Spin readout inside the box, extended by one for plus boundary and by zero for free boundary. -/
def localSpin {r : ℕ} (plus : Bool) (σ : BoxConfig r) (x : Site) : ℝ :=
  if hx : x ∈ box r then (if σ ⟨x,hx⟩ then 1 else -1) else if plus then 1 else 0

/-- Gibbs weight at unit coupling and zero magnetic field. The sum counts each interior bond once
and includes both outer faces for the plus-boundary weight. -/
def weight {r : ℕ} (β : ℝ) (plus : Bool) (σ : BoxConfig r) : ℝ :=
  Real.exp (β * ∑ x : ↥(box r), localSpin plus σ x * ∑ j : Fin 3,
    (localSpin plus σ (x.val + Pi.single j 1) +
      (if x.val - Pi.single j 1 ∈ box r then 0 else localSpin plus σ (x.val - Pi.single j 1))))

/-- Infinite-volume spontaneous magnetization with plus boundary determines βc. -/
def criticalBeta : ℝ := sInf {β : ℝ | 0 ≤ β ∧ ∃ m > (0 : ℝ),
  Tendsto (fun r => (∑ σ : BoxConfig r, localSpin true σ 0 * weight β true σ) /
    ∑ σ : BoxConfig r, weight β true σ) atTop (𝓝 m)}

/-- An infinite-volume spin assignment on the cubic lattice. -/
abbrev SpinConfiguration : Type := Site → Bool

open scoped Classical in
/-- Probability of a cylinder event under the normalized finite-box Gibbs weights.
For each fixed cylinder, sufficiently large boxes contain its support. -/
def boxCylinderProbability (β : ℝ) (r : ℕ) (sites : Finset Site) (pattern : ↥sites → Bool) : ℝ :=
  (∑ σ : BoxConfig r, if ∀ i : ↥sites, ∃ h : i.val ∈ box r,
      σ ⟨i.val, h⟩ = pattern i then weight β false σ else 0) / ∑ σ : BoxConfig r, weight β false σ

/-- The infinite-volume free-boundary state at unit coupling and zero field.
All finite spin patterns determine the law on the countable product of two-point spaces. -/
def IsFreeBoundaryState (β : ℝ) (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ (sites : Finset Site) (pattern : ↥sites → Bool),
    Tendsto (fun r => boxCylinderProbability β r sites pattern) atTop
      (𝓝 ((ν.toMeasure {σ | ∀ i : ↥sites, σ i.val = pattern i}).toReal))

/-- A real Schwartz probe on three-dimensional Euclidean spacetime. -/
abbrev RealTest : Type := SchwartzMap (Point 2) ℝ

/-- A real tempered distribution with the strong dual topology of uniform convergence
on bounded sets of Schwartz probes. -/
abbrev TemperedField : Type := StrongDual ℝ RealTest

/-- Borel σ-algebra of the strong dual, for the continuum field law. -/
instance : MeasurableSpace TemperedField := borel TemperedField

/-- Physical position of site x at mesh a. -/
def latticePoint (a : ℝ) (x : Site) : Point 2 := fun i => a * (x i : ℝ)

/-- The signs +1 and −1 encoded by the two Boolean values. -/
def spinValue (σ : SpinConfiguration) (x : Site) : ℝ := if σ x then 1 else -1

/-- Convergence along the mesh filter L in law on the strong Schwartz dual,
tested against every bounded continuous real observable. -/
def ConvergesInLawAlong (L : Filter ℝ) (ν : ProbabilityMeasure SpinConfiguration)
    (embed : ℝ → SpinConfiguration → TemperedField) (μ : ProbabilityMeasure TemperedField) : Prop :=
  ∀ F : TemperedField →ᵇ ℝ, Integrable (fun ω => F ω) μ.toMeasure ∧
    (∀ a : ℝ, 0 < a → Integrable (fun σ => F (embed a σ)) ν.toMeasure) ∧
    Tendsto (fun a => ∫ σ, F (embed a σ) ∂ν.toMeasure) L
      (𝓝 (∫ ω, F ω ∂μ.toMeasure))

/-- Convergence of every finite product of smeared fields along the same mesh filter L. -/
def ConvergesInMixedMomentsAlong (L : Filter ℝ) (ν : ProbabilityMeasure SpinConfiguration)
    (embed : ℝ → SpinConfiguration → TemperedField) (μ : ProbabilityMeasure TemperedField) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest),
    let moment (ω : TemperedField) := ∏ i, ω (f i)
    Integrable moment μ.toMeasure ∧
    (∀ a : ℝ, 0 < a → Integrable (fun σ => moment (embed a σ)) ν.toMeasure) ∧
    Tendsto (fun a => ∫ σ, moment (embed a σ) ∂ν.toMeasure) L
      (𝓝 (∫ ω, moment ω ∂μ.toMeasure))

/-- Complex tempered distributions on the full n-point configuration spaces. -/
abbrev MomentDistribution : Type := (n : ℕ) → Test 2 n →L[ℂ] ℂ

/-- On simple tensors the full Schwartz distributions are precisely the finite
mixed moments of μ. Restricting the very same distributions to °S supplies the OS family. -/
def RepresentsFieldMoments (M : MomentDistribution) (μ : ProbabilityMeasure TemperedField)
    (S : SchwingerFamily 2) : Prop :=
  (∀ (n : ℕ) (f : Fin n → RealTest), ∃ tensor : Test 2 n,
    (∀ x, tensor x = (∏ i, f i (x i) : ℝ)) ∧
    M n tensor = ((∫ ω, ∏ i, ω (f i) ∂μ.toMeasure : ℝ) : ℂ)) ∧
  (∀ (n : ℕ) (f : ZeroTest 2 n), S n f = M n f.val)

/-- Simultaneous Euclidean motions of all insertion points preserve the full moment
distributions, including their action on tests meeting a coincidence diagonal. -/
def IsEuclideanInvariant (M : MomentDistribution) : Prop :=
  ∀ (n : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ) (a : Point 2), R.transpose * R = 1 →
    ∀ f g : Test 2 n, (∀ x, g x = f (fun i => R.mulVec (x i) + a)) → M n g = M n f

/-- Positivity for polynomials in positive-time smeared fields, allowing
overlap among all the tests in each monomial (Atlas 13 and 89). -/
def PolynomialReflectionPositive (μ : ProbabilityMeasure TemperedField) : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ) (c : Fin k → ℂ)
    (f g : (i : Fin k) → Fin (n i) → RealTest),
    (∀ i j x, x ∈ tsupport (f i j : Point 2 → ℝ) → 0 < x 0) →
    (∀ i j x, g i j x = f i j (timeReflection 2 x)) →
    let form := fun ω : TemperedField =>
      (∑ i, starRingEnd ℂ (c i) * ∏ j, (ω (g i j) : ℂ)) *
        ∑ i, c i * ∏ j, (ω (f i j) : ℂ)
    Integrable form μ.toMeasure ∧ 0 ≤ (∫ ω, form ω ∂μ.toMeasure).re

/-- Cluster decomposition of mixed Schwartz moments under a translation of
the second block to infinity. By linearity this tests all field polynomials. -/
def PolynomialCluster (μ : ProbabilityMeasure TemperedField) : Prop :=
  ∀ (n m : ℕ) (f : Fin n → RealTest) (g : Fin m → RealTest)
    (h : Point 2 → Fin m → RealTest),
    (∀ a j x, h a j x = g j (x - a)) →
    Tendsto (fun a => ∫ ω, (∏ i, ω (f i)) * ∏ j, ω (h a j) ∂μ.toMeasure)
      (cocompact (Point 2))
      (𝓝 ((∫ ω, ∏ i, ω (f i) ∂μ.toMeasure) * ∫ ω, ∏ j, ω (g j) ∂μ.toMeasure))

end
end ConstructiveQFT.Model.Ising3D
