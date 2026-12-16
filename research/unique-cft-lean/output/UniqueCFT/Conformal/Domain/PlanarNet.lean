module

public import UniqueCFT.Conformal.Spectrum.Actual
public import UniqueCFT.Conformal.Domain.PlaneLocal
public import UniqueCFT.Lattice.Planar.Canonical
public import UniqueCFT.Lattice.Planar.Reading

/-! The plane net in the very same Wightman representation as the
heat semigroup. Every bounded truncation of an adapted sharp-time
reading belongs to its local algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Coupling Entropy Entropy.Planar Entropy.Sweep
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (D : Records μ)

def planeReading : Set ℂ → VonNeumannAlgebra (space R) :=
  represent (identification hμ hR).symm ∘ D.net

theorem planeReading_unique (E : Records μ) :
    planeReading hμ hR D = planeReading hμ hR E := by
  rw [planeReading, planeReading, D.unique_of_limit (ν := ν) hμ E]

theorem planeReading_local : PlanarLocal (planeReading hμ hR D) :=
  represent_local _ (D.local_of_limit (ν := ν) hμ)

theorem planeReading_rigid : PlanarRigid (GNS.vacuum R) (planeReading hμ hR D) := by
  have he := represent_rigid (identification hμ hR).symm (D.rigid_of_limit (ν := ν) hμ)
  rw [← identification_vacuum hμ hR, LinearIsometryEquiv.symm_apply_apply] at he
  exact he

theorem planeReading_cover (r : ℝ) : CircleCover (planeReading hμ hR D) r :=
  represent_cover _ (D.circleCover_of_limit (ν := ν) hμ r)

theorem planeReading_update {A : Set ℂ} {i : Patch} (hi : closure i.window ⊆ A) :
    (identification hμ hR).symm.conjStarAlgEquiv (D.update i) ∈ planeReading hμ hR D A :=
  D.represent_update_mem _ hi

theorem planeReading_cutoff (F : Plane.Reading globalGerm μ.toMeasure)
    {A K : Set ℂ} (ho : IsOpen A) (ha : A.Nonempty) (hk : K ⊆ A) (hc : IsCompact K)
    {f : RealTest} {s : ℝ} (hm : AEStronglyMeasurable[localGerm K] (F.value f s) μ.toMeasure)
    (n : ℕ) : F.cutoff (identification hμ hR) f s n ∈ planeReading hμ hR D A :=
  D.represent_reading_mem (identification hμ hR).symm ho ha hk hc
    (Plane.record (F.measurable f s) n) (Plane.record hm n).measurable

end UniqueCFT.GNS.Spectrum.Wick
end
