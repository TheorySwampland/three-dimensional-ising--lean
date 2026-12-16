module

public import UniqueCFT.Entropy.Contact.SeamReading
public import UniqueCFT.Entropy.Contact.SeamSystem
public import UniqueCFT.Entropy.Contact.SeamUpdate

/-! Removal of a circular seam in a spatial net made of multiplication
operators and reference-law resampling projections. The remaining
hypotheses concern only the classical records on the common field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.System

open MeasureTheory Filter Set Metric

variable {α ι : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} (X : System m μ ι) {r : ℝ}

/-- Every point in A has a neighborhood on which all inner stages have
labels in S. The neighborhood size need not be uniform. -/
def Fine (A : Set ℂ) (S : Set ι) : Prop :=
  ∀ z ∈ A, ∃ d : ℝ, 0 < d ∧ ∀ j, closure (X.window j) ⊆ ball z d → j ∈ S

/-- The small updates used to test update i. -/
def cuts (i : ι) (S : Set ι) : Set ι := {j | j ∈ S ∧ X.window j ⊆ X.core i}

/-- Two classical forms of seam removal. The first is local generation
of the window record. The second is the converse exterior test for all
small cores in an update. -/
structure SeamRecords (r : ℝ) : Prop where
  generate : ∀ (i : ι) (c : ℂ) (S : Set ι), X.Fine (X.window i \ sphere c r) S →
    ∀ s : Set α, MeasurableSet[X.record (X.window i)] s →
      ∃ t, MeasurableSet[⨆ j : ↥S, X.record (X.window j.val)] t ∧ s =ᵐ[μ] t
  remove : ∀ (i : ι) (c : ℂ) (S : Set ι), X.Fine (X.core i \ sphere c r) S →
    ExteriorMeet m (X.record (X.core i)ᶜ) μ
      (fun j : ↥(X.cuts i S) => X.record (X.core j.val)ᶜ)

variable [IsFiniteMeasure μ] [Fact (m ≤ m₀)]

/-- Generation by all local stages away from the seam. The full
projection is recovered by testing smaller fixed-vector equations. -/
theorem stage_le_of_classical (hs : X.Split)
    (hr : ∀ i, Reference μ (X.record (X.window i)) (X.record (X.core i)ᶜ)
      (X.record (X.window i \ X.core i)) (X.q i))
    (i : ι) (S : Set ι)
    (hgen : ∀ s : Set α, MeasurableSet[X.record (X.window i)] s →
      ∃ t, MeasurableSet[⨆ j : ↥S, X.record (X.window j.val)] t ∧ s =ᵐ[μ] t)
    (hremove : ExteriorMeet m (X.record (X.core i)ᶜ) μ
      (fun j : ↥(X.cuts i S) => X.record (X.core j.val)ᶜ))
    {T : VonNeumannAlgebra (Space m μ)} (ht : ∀ j ∈ S, X.stage j ≤ T) :
    X.stage i ≤ T := by
  have hlocal : ∀ D ∈ readings m (X.record (X.window i)) μ, D ∈ T :=
    readings_mem_of_generation (R := fun j : ↥S => X.record (X.window j.val))
      (X.sub _) (fun _ => X.sub _) hgen
      (fun j _ h => ht _ j.property ((X.correction j.val).reading_mem h))
  refine (X.correction i).stage_le.mpr ⟨?_, hlocal⟩
  apply (X.correction i).mem_of_small hremove
  · intro j
    exact X.mono (compl_subset_compl.mpr ((X.inside j.val).trans j.property.2))
  · intro j
    have hn := X.nested hs ((X.inside j.val).trans j.property.2) (j.property.2.trans (X.inside i))
    exact hn.test_update (X.correction i) (X.correction j.val) (hr i) (hr j.val) hlocal
      (ht _ j.property.1 (X.correction j.val).mem_stage)

theorem stage_le_of_fine (hs : X.Split)
    (hr : ∀ i, Reference μ (X.record (X.window i)) (X.record (X.core i)ᶜ)
      (X.record (X.window i \ X.core i)) (X.q i))
    (hd : X.SeamRecords r) (i : ι) (c : ℂ) (S : Set ι)
    (hf : X.Fine (X.window i \ sphere c r) S)
    {T : VonNeumannAlgebra (Space m μ)} (ht : ∀ j ∈ S, X.stage j ≤ T) :
    X.stage i ≤ T :=
  X.stage_le_of_classical hs hr i S (hd.generate i c S hf)
    (hd.remove i c S (fun z hz => hf z ⟨X.inside i hz.1, hz.2⟩)) ht

/-- The disk-cover property used in the straight-tube argument. -/
theorem circleCover (hs : X.Split)
    (hr : ∀ i, Reference μ (X.record (X.window i)) (X.record (X.core i)ᶜ)
      (X.record (X.window i \ X.core i)) (X.q i))
    (hd : X.SeamRecords r) : Sweep.CircleCover X.net r := by
  intro A _ _ c T h
  apply X.net_le.mpr
  intro i hi
  let S := {j | X.stage j ≤ T}
  refine X.stage_le_of_fine hs hr hd i c S ?_ (fun _ h => h)
  intro z hz
  obtain ⟨d, hp, _, he⟩ := h z ⟨hi (subset_closure hz.1), hz.2⟩
  exact ⟨d, hp, fun j hj => (X.stage_le hj).trans he⟩

end UniqueCFT.Entropy.Planar.System
end
