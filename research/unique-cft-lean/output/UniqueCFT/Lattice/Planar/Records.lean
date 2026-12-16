module

public import UniqueCFT.Lattice.Planar.Patch
public import UniqueCFT.Entropy.Planar.Basis.Window

/-! Corrected local resampling on the genuine magnetic plane germ.
The density data depend on the bulk law and the two geometric regions.
All operators act on the same plane Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Coupling QFTModel.Ising3D

instance globalGermFact : Fact (globalGerm ≤ (inferInstance : MeasurableSpace TemperedField)) :=
  ⟨localGerm_le _⟩

/-- The bounded reciprocal reference densities on all physical patches. -/
structure Records (μ : FieldLaw) where
  q : Patch → TemperedField → ℝ
  measurable : ∀ i, AEStronglyMeasurable[globalGerm] (q i) μ.toMeasure
  bound : ∀ i, ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂μ.toMeasure, 1 / K ≤ q i ω ∧ q i ω ≤ K
  reference : ∀ i, Reference μ.toMeasure (localGerm i.window) (localGerm i.coreᶜ)
    (localGerm i.ring) (q i)

namespace Records

variable {μ : FieldLaw} (D : Records μ)

/-- The update correction is normalized because the reference is a
conditional law. -/
theorem correction (i : Patch) :
    Correction globalGerm (localGerm i.coreᶜ) μ.toMeasure (D.q i) :=
  ⟨localGerm_le_globalGerm _, D.measurable i, D.bound i,
    (D.reference i).normalized (localGerm_le _)⟩

def system : System globalGerm μ.toMeasure Patch where
  record := localGerm
  mono := fun _ _ h => localGerm_mono h
  sub := localGerm_le_globalGerm
  core := Patch.core
  window := Patch.window
  inside := Patch.inside
  q := D.q
  correction := D.correction

abbrev net : Set ℂ → VonNeumannAlgebra (Space globalGerm μ.toMeasure) := D.system.net

abbrev update (i : Patch) : Op (Space globalGerm μ.toMeasure) := (D.correction i).op

theorem isotone : Monotone D.net := D.system.isotone

theorem update_mem {A : Set ℂ} {i : Patch}
    (hi : closure i.window ⊆ A) : D.update i ∈ D.net A :=
  D.system.update_mem (i := i) hi

end Records
end UniqueCFT.Entropy.Planar
end
