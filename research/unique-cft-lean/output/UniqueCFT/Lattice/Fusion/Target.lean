module

public import UniqueCFT.Lattice.Fusion.Separation
public import UniqueCFT.Lattice.Fusion.Leg.Bounds
public import UniqueCFT.Lattice.Fusion.Leg.Read

/-! A common shell family for all positive magnetic tests at a prescribed dose. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (NormalizationTest RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit hiding RealTest
open IsingI.BoxHit (density)
open Mixing (WindowTest sinhQuotient)

def shellFamily (n D N : ℕ) (i : Fin N) := evenShell (shellRadius n D i)

def innerReading (ν : CriticalState) (p : NormalizationTest) (n : ℕ) (f : RealTest)
    (z : Site) : ℝ :=
  Real.sqrt (density ν n) * sinhLeg ν p n f z / spinCorrelation ν z

def outerReading (ν : CriticalState) (p : NormalizationTest) (m : ℕ) (g : RealTest) : ℝ :=
  sinhLeg ν p m g 0 / Real.sqrt (density ν m)

def innerMean (ν : CriticalState) (p : NormalizationTest) (n D N : ℕ) (f : RealTest) : ℝ :=
  leftMean (shellFamily n D N) (innerReading ν p n f)

/-- The comparison constants are fixed before the accuracy and the probes. -/
def PairApproximation (ν : CriticalState) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (η : ℝ), 0 < η ∧ η ≤ 1/8 ∧ ∀ n m D : ℕ,
      LegBounds ν n m D N C η →
      ∀ (p : NormalizationTest) (f g : RealTest), WindowTest 2 3 f → WindowTest (1/2) 1 g →
      (∀ L : ℕ, ∑ i, boxDose ν p n f L i ≤ C / Real.sqrt (density ν n)) →
      (∀ L : ℕ, ∑ i, boxDose ν p m g L i ≤ C / Real.sqrt (density ν m)) →
      (∀ i : Fin N, ∀ z ∈ evenShell (shellRadius n D i),
        |sinhLeg ν p m g z / Real.sqrt (density ν m) - sinhLeg ν p m g 0 /
          Real.sqrt (density ν m)| ≤ C * η) →
      |innerMean ν p n D N f| ≤ 20*C^3 ∧ |outerReading ν p m g| ≤ 20*C^3 ∧
      |sinhQuotient ν p n m f g / (Real.sqrt (density ν m) / Real.sqrt (density ν n)) -
        innerMean ν p n D N f * outerReading ν p m g| ≤ ε

end UniqueCFT.Fusion

end
