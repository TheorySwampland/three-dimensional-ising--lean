module

public import ConstructiveQFT.OsterwalderSchraderAxiom.ScalarField
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The unit nearest-neighbor Ising ferromagnet on the cubic lattice at zero external field.
The onset of spontaneous plus-boundary magnetization fixes the inverse temperature.
Free boxes at that same temperature determine the law used for field observables. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

/-- A site of the unit cubic lattice. -/
abbrev Site : Type := Fin 3 → ℤ

/-- The cube of radius r about the origin. -/
def box (r : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r

/-- A spin configuration inside the box. -/
abbrev BoxConfig (r : ℕ) : Type := ↥(box r) → Bool

/-- A configuration of the infinite spin system. -/
abbrev SpinConfiguration : Type := Site → Bool

/-- Read the two spin values as real numbers. -/
def spinValue (σ : SpinConfiguration) (x : Site) : ℝ := if σ x then 1 else -1

/-- The two boundary conditions used to locate criticality and to sample spins. -/
inductive Boundary where
  | free
  | plus

/-- Exterior spins contribute zero to a free bond and one to a plus bond. -/
def localSpin {r : ℕ} (bc : Boundary) (σ : BoxConfig r) (x : Site) : ℝ :=
  if hx : x ∈ box r then (if σ ⟨x, hx⟩ then 1 else -1)
  else match bc with
    | .free => 0
    | .plus => 1

/-- Gibbs weight with unit coupling. Count interior and outgoing positive bonds once,
and add the exterior bonds through the three negative faces. -/
def weight {r : ℕ} (β : ℝ) (bc : Boundary) (σ : BoxConfig r) : ℝ :=
  Real.exp (β * ∑ x : ↥(box r), localSpin bc σ x * ∑ j : Fin 3,
    (localSpin bc σ (x.val + Pi.single j 1) +
      (if x.val - Pi.single j 1 ∈ box r then 0 else localSpin bc σ (x.val - Pi.single j 1))))

/-- Finite-volume expectation for either choice of boundary condition. -/
def boxExpectation (r : ℕ) (β : ℝ) (bc : Boundary) (f : BoxConfig r → ℝ) : ℝ :=
  (∑ σ, f σ * weight β bc σ) / ∑ σ : BoxConfig r, weight β bc σ

/-- The threshold for strictly positive infinite-volume plus-boundary magnetization. -/
def criticalBeta : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ m > (0 : ℝ),
    Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 m)}

open scoped Classical in
/-- Free-box probability of a finite spin pattern. Eventually the box contains every site
in the pattern. -/
def boxCylinderProbability (β : ℝ) (r : ℕ) (sites : Finset Site) (pattern : ↥sites → Bool) : ℝ :=
  boxExpectation r β .free fun σ =>
    if ∀ i : ↥sites, ∃ h : i.val ∈ box r, σ ⟨i.val, h⟩ = pattern i then 1 else 0

/-- Local weak limit of the free Gibbs measures, specified on all finite cylinders. -/
def IsFreeBoundaryState (β : ℝ) (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ (sites : Finset Site) (pattern : ↥sites → Bool),
    Tendsto (fun r => boxCylinderProbability β r sites pattern) atTop
      (𝓝 ((ν.toMeasure {σ | ∀ i : ↥sites, σ i.val = pattern i}).toReal))

/-- The infinite-volume free state of the critical zero-field lattice model. -/
abbrev CriticalState : Type := {ν : ProbabilityMeasure SpinConfiguration // IsFreeBoundaryState criticalBeta ν}

/-- Physical location of a lattice site at mesh a. -/
def latticePoint (a : ℝ) (x : Site) : Point 2 := fun i => a * (x i : ℝ)

end
end ConstructiveQFT.Model.Ising3D.ScalingLimit
