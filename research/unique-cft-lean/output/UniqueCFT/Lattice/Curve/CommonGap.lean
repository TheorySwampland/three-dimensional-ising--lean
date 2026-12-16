module

public import UniqueCFT.Lattice.Curve.CommonGeometry
import Mathlib.Tactic.Linarith

/-! Each retained half agrees with the original shared record
throughout a neighborhood of its own quantum endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric

variable {P L R A Y Γ : Set ℂ} {D δ : ℝ}

theorem BandCut.gaps (h : BandCut Γ D δ P (L ∪ R) A Y) (hδ : δ < D)
    (hd : Disjoint (closure (A ∪ L)) (closure (Y ∪ R))) :
    Disjoint (closure A) (closure (P \ closure L)) ∧
      Disjoint (closure Y) (closure (P \ closure R)) := by
  have hsep : Disjoint (closure (A ∪ Y)) (closure (P \ (L ∪ R))) := by
    have hi : P \ (L ∪ R) ⊆ (thickening (D-δ) (A ∪ Y))ᶜ := by
      intro z hz he
      obtain ⟨x,hx,hxz⟩ := mem_thickening_iff.mp he
      obtain ⟨y,hy,hyz⟩ := mem_thickening_iff.mp (h.band hz)
      linarith only [h.far _ hx _ hy,hxz,hyz,dist_triangle x z y,dist_comm x z]
    have hh := closure_minimal hi isOpen_thickening.isClosed_compl
    exact disjoint_left.mpr fun _ hx hz =>
      hh hz (closure_subset_thickening (sub_pos.mpr hδ) _ hx)
  constructor
  · have he : P \ closure L ⊆ (P \ (L ∪ R)) ∪ R := by
      rintro z ⟨hz,hz'⟩
      by_cases h : z ∈ R
      · exact .inr h
      exact .inl ⟨hz,fun hu => hu.elim (fun hl => hz' (subset_closure hl)) h⟩
    refine Disjoint.mono_right (closure_mono he) ?_
    rw [closure_union]
    exact disjoint_union_right.mpr ⟨hsep.mono_left (closure_mono subset_union_left),
      hd.mono (closure_mono subset_union_left) (closure_mono subset_union_right)⟩
  · have he : P \ closure R ⊆ (P \ (L ∪ R)) ∪ L := by
      rintro z ⟨hz,hz'⟩
      by_cases h : z ∈ L
      · exact .inr h
      exact .inl ⟨hz,fun hu => hu.elim h (fun hr => hz' (subset_closure hr))⟩
    refine Disjoint.mono_right (closure_mono he) ?_
    rw [closure_union]
    exact disjoint_union_right.mpr ⟨hsep.mono_left (closure_mono subset_union_right),
      hd.symm.mono (closure_mono subset_union_left) (closure_mono subset_union_right)⟩

end UniqueCFT.Entropy.Sweep.Curve
end
