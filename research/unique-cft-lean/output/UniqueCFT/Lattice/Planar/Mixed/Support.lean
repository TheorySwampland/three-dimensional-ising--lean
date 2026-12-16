module

public import UniqueCFT.Lattice.Planar.Mixed.Net
public import UniqueCFT.Lattice.Planar.Seam

/-! A correction can use arbitrary exterior records even when
its update is confined to a smaller open quantum region. Local
generation removes the interfaces of the classical part. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling Narrow Set Metric PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ) {U V W : Set ℂ}

include hμ

theorem diagonal_complement (h : PlanePartition U W V) :
    diagonal μ Vᶜ ≤ D.mixed U W := by
  let S (i : Bool) := if i then U else W
  let M : FieldRecord := ⟨⨆ i, localGerm (S i),iSup_le fun i => localGerm_le _⟩
  have hloc : ∀ z ∈ interior Vᶜ \ ((U ∪ W) ∪ V)ᶜ, ∃ d : ℝ, 0 < d ∧ localGerm (ball z d) ≤ M.val := by
    intro z hz
    have he : z ∈ U ∪ W := (not_not.mp hz.2).resolve_right (interior_subset hz.1)
    rcases he with he|he
    · obtain ⟨d,hd,hi⟩ := isOpen_iff.mp h.left z he
      exact ⟨d,hd,(localGerm_mono hi).trans (le_iSup (fun i => localGerm (S i)) true)⟩
    · obtain ⟨d,hd,hi⟩ := isOpen_iff.mp h.center z he
      exact ⟨d,hd,(localGerm_mono hi).trans (le_iSup (fun i => localGerm (S i)) false)⟩
  have hc : CurveCover (frontier Vᶜ) := by rw [frontier_compl]; exact h.right_curve
  rw [diagonal,algebra_le]
  refine readings_mem_of_generation (R := fun i => localGerm (S i))
    (localGerm_le_globalGerm _) (fun _ => localGerm_le_globalGerm _)
    ((locallyGenerated (ν := ν) hμ).events M hc h.seam hloc) ?_
  intro i _ hx
  cases i
  · exact le_join_right _ _ (reading_diagonal W hx)
  · exact le_join_left _ _ (D.readings_of_interior (locallyGenerated (ν := ν) hμ)
      h.left_curve h.left interior_subset hx)

/-- The update region may touch the classical region. Only the outer
reference window of the correction must stay off the opposite side. -/
theorem stage_mixed (h : PlanePartition U W V) (u : Patch)
    (hU : u.core ⊆ U) (hV : u.window ⊆ Vᶜ) :
    (D.correction u).stage (localGerm Vᶜ) ≤ D.mixed U W := by
  have hm := D.diagonal_complement hμ h
  refine (D.correction u).stage_le.mpr ⟨?_,fun _ hx => hm (reading_diagonal Vᶜ hx)⟩
  let S := {j : Patch | closure j.window ⊆ U}
  have hs := D.split (ν := ν) hμ
  have hgen := locallyGenerated (ν := ν) hμ
  have hf : D.system.Fine (u.core \ ∅) S := by
    intro x hx
    obtain ⟨d,hd,hi⟩ := isOpen_iff.mp h.left x (hU hx.1)
    exact ⟨d,hd,fun j hj => hj.trans hi⟩
  have he := D.remove_of_cut hs hgen isCompact_empty CurveCover.empty u S hf
  apply (D.correction u).mem_of_small he
  · intro j
    exact localGerm_mono (compl_subset_compl.mpr (j.val.inside.trans j.property.2))
  · intro j
    have hn := D.system.nested hs (i := u) (j := j.val)
      (j.val.inside.trans j.property.2) (j.property.2.trans u.inside)
    exact hn.test_update (D.correction u) (D.correction j.val)
      (D.reference u) (D.reference j.val)
      (fun _ hx => hm (reading_diagonal Vᶜ (readings_mono (localGerm_mono hV) hx)))
      (le_join_left _ _ (D.update_mem (i := j.val) j.property.1))

end UniqueCFT.Entropy.Planar.Records
end
