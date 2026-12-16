import IsingI.Magnetic.Lower
import IsingI.Wall.Continuity
import IsingI.Magnetic
open ConstructiveQFT.Model.Ising3D.ScalingLimit IsingI
#check Magnetic.small_field
#print axioms IsingI.Magnetic.small_field
#print axioms IsingI.Magnetic.homogeneous_response
#print axioms IsingI.Magnetic.tendsto_boxMean
#print axioms IsingI.Magnetic.finite_response
#print axioms IsingI.Magnetic.finite_small_field
#print axioms IsingI.Magnetic.response_cutoff
#print axioms IsingI.Magnetic.exists_differential_bound
example (ν : CriticalState) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → ∀ (D : Finset Site) (x : ↥D),
      DSS.mean (Wall.J D) (fun _ => c * (Real.sqrt ((R : ℝ)^3 * boxSusceptibility ν R))⁻¹ /
        (Record.bubble ν R / Record.mass ν R)) x ≤ Real.sqrt (axialCorrelation ν R) / 4 :=
  Magnetic.small_field ν
example (ν : CriticalState) : plusMagnetizationLimit criticalBeta = 0 :=
  Wall.plus_zero_of_small_field ν (Magnetic.small_field ν)
#print axioms IsingI.Magnetic.homogeneous_lower
