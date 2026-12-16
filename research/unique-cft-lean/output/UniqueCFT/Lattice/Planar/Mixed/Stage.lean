module

public import UniqueCFT.Lattice.Planar.Mixed.Support

/-! The quantum core and the full classical window generate the
original resampling stage without any collar loss. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open Coupling Narrow Set Metric PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ

theorem stage_le_mixed (u : Patch) : D.system.stage u ≤ D.mixed u.core u.window := by
  have hm : diagonal μ u.window ≤ D.mixed u.core u.window := le_join_right _ _
  refine (D.correction u).stage_le.mpr ⟨?_,fun _ hx => hm (reading_diagonal u.window hx)⟩
  let S := {j : Patch | closure j.window ⊆ u.core}
  have hs := D.split (ν := ν) hμ
  have hf : D.system.Fine (u.core \ ∅) S := by
    intro x hx
    obtain ⟨d,hd,hi⟩ := isOpen_iff.mp u.open_core x hx.1
    exact ⟨d,hd,fun j hj => hj.trans hi⟩
  have he := D.remove_of_cut hs (locallyGenerated (ν := ν) hμ)
    isCompact_empty CurveCover.empty u S hf
  apply (D.correction u).mem_of_small he
  · intro j
    exact localGerm_mono (compl_subset_compl.mpr (j.val.inside.trans j.property.2))
  · intro j
    have hn := D.system.nested hs (i := u) (j := j.val)
      (j.val.inside.trans j.property.2) (j.property.2.trans u.inside)
    exact hn.test_update (D.correction u) (D.correction j.val)
      (D.reference u) (D.reference j.val)
      (fun _ hx => hm (reading_diagonal u.window hx))
      (le_join_left _ _ (D.update_mem (i := j.val) j.property.1))

end UniqueCFT.Entropy.Planar.Records
end
