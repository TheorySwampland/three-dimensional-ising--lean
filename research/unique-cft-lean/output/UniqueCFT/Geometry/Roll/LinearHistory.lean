module

public import UniqueCFT.Geometry.Roll.Linear
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Borel dependence of the motion history on its cutoff time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Metric

theorem graph_measurable (R κ : ℝ) :
    MeasurableSet {p : ℝ × ℂ | p.2 ∈ swept R κ p.1} := by
  let A (s : ℝ) := {p : ℝ × ℂ | s < p.1 ∧ dist p.2 (s:ℂ) < live R κ s}
  let B := {p : ℝ × ℂ | 0 ≤ p.1 ∧ dist p.2 (p.1:ℂ) < live R κ p.1}
  have he : {p : ℝ × ℂ | p.2 ∈ swept R κ p.1} = B ∪ ⋃ s ≥ 0, A s := by
    ext p
    simp only [B,A,swept,mem_ofPred_eq,mem_union,mem_iUnion,mem_Icc]
    constructor
    · rintro ⟨s,⟨h₁,h₂⟩,hu⟩
      rcases h₂.eq_or_lt with rfl | h₂
      · exact Or.inl ⟨h₁,hu⟩
      · exact Or.inr ⟨s,h₁,h₂,hu⟩
    · rintro (⟨h₁,hu⟩|⟨s,h₁,h₂,hu⟩)
      · exact ⟨_,⟨h₁,le_rfl⟩,hu⟩
      · exact ⟨s,⟨h₁,h₂.le⟩,hu⟩
  rw [he]
  have ho : IsOpen (⋃ s ≥ 0, A s) := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)
  exact ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt (measurable_snd.dist (Complex.continuous_ofReal.measurable.comp measurable_fst))
      (measurable_const.sub (measurable_const.mul measurable_fst)))).union ho.measurableSet

variable {R κ h s : ℝ}

theorem history_eq (hs : s ∈ Icc 0 h) :
    ball (0:ℂ) R ∪ (wing R κ h ∩ swept R κ s) = swept R κ s := by
  refine Subset.antisymm (union_subset (initial_disk hs.1) inter_subset_right) ?_
  intro z hz
  exact or_iff_not_imp_left.mpr fun hn => ⟨⟨monotone R κ hs.2 hz,hn⟩,hz⟩

theorem initial_union (hh : 0 ≤ h) :
    wing R κ h ∪ ball (0:ℂ) R = swept R κ h := by
  rw [wing,sdiff_union_of_subset (initial_disk hh)]

end UniqueCFT.Geometry.Roll.Linear
end
