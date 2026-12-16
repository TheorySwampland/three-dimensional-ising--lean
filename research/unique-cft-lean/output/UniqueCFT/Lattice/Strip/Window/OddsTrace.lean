module

public import UniqueCFT.Lattice.Strip.Window.OddsRegion
public import UniqueCFT.Lattice.Strip.Window.KernelGerm
public import UniqueCFT.Lattice.Transfer.Approaches
import Mathlib.Tactic.FinCases

/-! Passage from moving planar records to the continuum projection.
Adding compact seams to the closed limiting region accommodates all
choices of boundary labels in the Boolean operations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Set Filter Metric Bornology QFTModel.Ising3D

variable {a : ℕ → ℝ} {S : ℕ → Finset PlaneSite} {U Γ : Set ℂ}
    {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

theorem lifted_planePoint (a : ℝ) (i : PlaneSite) :
    Germ.planePoint a (planeEmbed i) = planarPoint a i :=
  point_plane _ _ _

theorem approaches_of_record (hf : frontier U ⊆ Γ)
    (hr : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ i : PlaneSite,
      planarPoint (a n) i ∉ thickening d Γ → (i ∈ S n ↔ planarPoint (a n) i ∈ U)) :
    Germ.Approaches a (closure U ∪ Γ) Γ (lifted S) := by
  constructor
  · refine .of_forall fun n j hj => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    rfl
  · intro d hd
    filter_upwards [hr d hd] with n hn
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [lifted_planePoint]
    by_cases he : planarPoint (a n) i ∈ thickening d Γ
    · exact thickening_subset_of_subset d subset_union_right he
    · exact closure_subset_thickening hd _
        (subset_closure (Or.inl (subset_closure ((hn i he).mp hi))))
  · intro d hd
    filter_upwards [hr d hd] with n hn
    intro j hj
    let i : PlaneSite := ![j 1, j 2]
    have he : planeEmbed i = j := by
      funext k
      fin_cases k
      · exact hj.symm
      · rfl
      · rfl
    rw [← he, lifted_planePoint]
    intro h hu
    refine Finset.mem_image_of_mem planeEmbed ((hn _ hu).mpr ?_)
    have hg : planarPoint (a n) i ∉ Γ := fun hs => hu (self_subset_thickening hd _ hs)
    exact interior_subset (by
      by_contra hi
      exact hg (hf ⟨h.resolve_right hg, hi⟩))

theorem RegularRecord.traced (h : RegularRecord a S)
    (r : UniqueCFT.Transfer.Realization ν p a μ) : Traced r S := by
  obtain ⟨U, Γ, hu, hc, hΓ, hf, hs⟩ := h
  have hi : frontier (closure U ∪ Γ) ⊆ Γ := by
    intro x hx
    rcases frontier_union_subset _ _ hx with h | h
    · exact hf (frontier_closure_subset h.1)
    · exact hc.isClosed.frontier_subset h.2
  exact ⟨closure U ∪ Γ, r.germ_limit_of_approaches
    (hu.closure.union hc.isBounded) (isClosed_closure.union hc.isClosed)
    hΓ hi subset_union_right (approaches_of_record hf hs)⟩

end UniqueCFT.StripWindow.Likelihood
end
