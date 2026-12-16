module

public import UniqueCFT.Lattice.GermJoin.Split
public import UniqueCFT.Lattice.Planar.SeamRemove

/-! Removal of a circle from a cover of a planar observation region.
The hypotheses concern only a genuine subsequential lattice limit and
the corrected physical readings on that law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling
open Narrow (CurveCover)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ)

theorem seamRecords_of_generation (h : LocallyGenerated μ) (r : ℝ) :
    D.system.SeamRecords r where
  generate i c S := D.generate_of_fine h (CurveCover.sphere c r) i S
  remove i c S := D.remove (D.split_of_generation h) h i c S

theorem circleCover_of_generation (h : LocallyGenerated μ) (r : ℝ) :
    Sweep.CircleCover D.net r :=
  D.system.circleCover (D.split_of_generation h) D.reference (D.seamRecords_of_generation h r)

theorem seamRecords (hμ : IsSubsequentialScalingLimit ν p a μ) (r : ℝ) :
    D.system.SeamRecords r :=
  D.seamRecords_of_generation (locallyGenerated (ν := ν) hμ) r

theorem circleCover_of_limit (hμ : IsSubsequentialScalingLimit ν p a μ) (r : ℝ) :
    Sweep.CircleCover D.net r :=
  D.circleCover_of_generation (locallyGenerated (ν := ν) hμ) r

end UniqueCFT.Entropy.Planar.Records
end
