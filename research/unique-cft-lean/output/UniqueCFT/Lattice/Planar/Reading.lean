module

public import UniqueCFT.Lattice.Planar.Cover
public import UniqueCFT.Entropy.Planar.Equivalence

/-! Localization of a bounded function of an inner plane record, on
the record Hilbert space and after vacuum reconstruction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling QFTModel.Ising3D

variable {μ : FieldLaw} (D : Records μ) {A K : Set ℂ} {g : TemperedField → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] E)

theorem reading_mem (ho : IsOpen A) (ha : A.Nonempty) (hk : K ⊆ A) (hc : IsCompact K)
    (h : RecordBound μ.toMeasure globalGerm g)
    (hm : AEStronglyMeasurable[localGerm K] g μ.toMeasure) : h.op ∈ D.net A := by
  obtain ⟨i, hi, hki⟩ := Patch.covers_compact ho ha hk hc
  exact D.system.reading_mem (i := i) hi
    ⟨g, h, hm.mono (localGerm_mono (hki.trans i.inside)), rfl⟩

theorem represent_reading_mem (ho : IsOpen A) (ha : A.Nonempty) (hk : K ⊆ A) (hc : IsCompact K)
    (h : RecordBound μ.toMeasure globalGerm g)
    (hm : AEStronglyMeasurable[localGerm K] g μ.toMeasure) :
    e.conjStarAlgEquiv h.op ∈ represent e (D.net A) :=
  represent_mem e (D.reading_mem ho ha hk hc h hm)

theorem represent_update_mem {i : Patch} (hi : closure i.window ⊆ A) :
    e.conjStarAlgEquiv (D.update i) ∈ represent e (D.net A) :=
  represent_mem e (D.update_mem hi)

end UniqueCFT.Entropy.Planar.Records
end
