module

public import UniqueCFT.Lattice.Strip.Window.GermExhaust
import Mathlib.Tactic.FinCases

/-! The truncated record approaches the truncated closed region. At a
fixed radius, the clearance needed at the original seam can depend on
both the radius and the requested precision. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Set Filter Metric QFTModel.Ising3D Likelihood
open Narrow (CurveCover)
open scoped Classical

variable {a : ℕ → ℝ} {S : ℕ → Finset PlaneSite} {U Γ : Set ℂ}

theorem LocalRead.approaches (h : LocalRead a S U Γ) (hc : IsClosed Γ)
    (hf : frontier U ⊆ Γ) (m : ℕ) :
    Narrow.Germ.Approaches a (region U Γ ∩ closedBall 0 (m : ℝ))
      (edge U Γ m) (truncate a (lifted S) m) := by
  constructor
  · filter_upwards [lifted_plane S] with n hn
    exact fun i hi => hn i (Finset.mem_filter.mp hi).1
  · intro δ hδ
    obtain ⟨η, hη, hcut⟩ := disk_clearance hc m hδ
    filter_upwards [h m η hη] with n hn
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
    obtain ⟨hi, hb⟩ := mem_truncate.mp hj
    rw [lifted_planePoint]
    by_cases he : planarPoint (a n) i ∈ thickening η Γ
    · have hsub : Γ ∩ closedBall (0 : ℂ) (m : ℝ) ⊆ region U Γ ∩ closedBall 0 (m : ℝ) :=
        fun _ hz => ⟨Or.inr hz.1, hz.2⟩
      exact thickening_subset_of_subset δ hsub (hcut _ hb he)
    · exact self_subset_thickening hδ _ ⟨Or.inl (subset_closure ((hn i hb he).mp hi)), hb⟩
  · intro δ hδ
    obtain ⟨η, hη, hcut⟩ := disk_clearance hc m hδ
    filter_upwards [h m η hη] with n hn
    intro j hj
    let i : PlaneSite := ![j 1, j 2]
    have he : planeEmbed i = j := by
      funext k
      fin_cases k
      · exact hj.symm
      · rfl
      · rfl
    rw [← he, lifted_planePoint, mem_truncate]
    intro hu hne
    have hx : planarPoint (a n) i ∉ thickening η Γ := fun hx =>
      hne (thickening_subset_of_subset δ subset_union_left (hcut _ hu.2 hx))
    have hg : planarPoint (a n) i ∉ Γ := fun h' => hx (self_subset_thickening hη _ h')
    exact ⟨(hn i hu.2 hx).mpr (interior_subset (interior_of_region hf hu.1 hg)),hu.2⟩

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

theorem LocalRead.germ_limit_cut (h : LocalRead a S U Γ)
    (r : UniqueCFT.Transfer.Realization ν p a μ) (hc : IsClosed Γ)
    (hg : CurveCover Γ) (hf : frontier U ⊆ Γ) (m : ℕ) :
    Entropy.Kosaki.GermLimit (UniqueCFT.Transfer.bulkMap μ)
      (UniqueCFT.Transfer.germSpace μ (region U Γ ∩ closedBall 0 (m : ℝ)))
      (fun n => UniqueCFT.Transfer.spinSpace (r.measure n) (truncate a (lifted S) m n)) :=
  r.germ_limit_of_approaches ((isCompact_closedBall _ _).inter_left (region_closed hc)).isBounded
    ((region_closed hc).inter isClosed_closedBall)
    (edge_cover hg m) (frontier_cut hf hc m) (edge_le m) (h.approaches hc hf m)

end UniqueCFT.StripWindow.Germ
end
