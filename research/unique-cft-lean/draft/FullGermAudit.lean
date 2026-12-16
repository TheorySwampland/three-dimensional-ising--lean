import UniqueCFT.Lattice.GermJoin.Split
import UniqueCFT.Lattice.Planar.Regular

open UniqueCFT UniqueCFT.Entropy UniqueCFT.Entropy.Planar
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

#print axioms UniqueCFT.Coupling.separated_join
#print axioms UniqueCFT.Coupling.locallyGenerated
#print axioms UniqueCFT.Coupling.germ_union_curve_le
#print axioms UniqueCFT.Entropy.Planar.Records.split
#print axioms UniqueCFT.Entropy.Planar.Records.seam_generate
#print axioms UniqueCFT.Entropy.Planar.Records.planarLocal
#print axioms UniqueCFT.Entropy.Planar.Records.rigid_of_split

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ in
example : Sweep.PlanarLocal D.net :=
  D.planarLocal (D.split (ν := ν) hμ) hμ

include hμ in
example : Sweep.PlanarRigid (vacuum Coupling.globalGerm μ.toMeasure) D.net :=
  D.rigid_of_split (D.split (ν := ν) hμ) hμ
