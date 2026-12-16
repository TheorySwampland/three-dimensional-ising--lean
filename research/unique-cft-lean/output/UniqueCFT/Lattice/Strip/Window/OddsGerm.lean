module

public import UniqueCFT.Lattice.Strip.Window.OddsPatch
public import UniqueCFT.Entropy.Transfer.GermClosure

/-! Exact identification of the limiting plane record for a physical
region. The limiting germ is insensitive to passing to the closure,
so all three patch projections act on the requested sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Narrow Filter Metric Bornology QFTModel.Ising3D Coupling
open UniqueCFT.Transfer Entropy.Kosaki

variable {a : ℕ → ℝ} {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

namespace StripWindow.Likelihood

/-- Away from the actual boundary no site is missed and no extra one is
recorded. The test applies equally to moving approximations of a region. -/
theorem germ_of_region (r : UniqueCFT.Transfer.Realization ν p a μ)
    {U : Set ℂ} {S : ℕ → Finset PlaneSite} (hu : IsBounded U)
    (hΓ : CurveCover (frontier U))
    (hs : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ i : PlaneSite,
      planarPoint (a n) i ∉ thickening d (frontier U) → (i ∈ S n ↔ planarPoint (a n) i ∈ U)) :
    GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (lifted S n)) := by
  have h := approaches_of_record (Set.Subset.refl _) hs
  rw [Set.union_eq_self_of_subset_right frontier_subset_closure] at h
  intro v x hv
  simpa only [germSpace, localGerm_closure] using
    r.germ_limit_of_approaches hu.closure isClosed_closure hΓ frontier_closure_subset
      frontier_subset_closure h (u := v) (x := x) hv

theorem germ_regionSites (r : UniqueCFT.Transfer.Realization ν p a μ)
    {U : Set ℂ} (hu : IsBounded U) (hΓ : CurveCover (frontier U)) :
    GermLimit (bulkMap μ) (germSpace μ U)
      (fun n => spinSpace (r.measure n) (lifted (regionSites r.limit.1 hu) n)) :=
  germ_of_region r hu hΓ fun _ _ => .of_forall fun n i _ => mem_regionSites _ hu n i

end StripWindow.Likelihood

namespace Entropy.Planar.Patch

open StripWindow.Likelihood

variable (u : Patch) (r : UniqueCFT.Transfer.Realization ν p a μ)

theorem ring_cover : CurveCover (frontier u.ring) :=
  (u.window_cover.union u.core_cover).mono
    (frontier_inter_seam (Set.Subset.refl _)
      (show frontier u.coreᶜ ⊆ frontier u.core by rw [frontier_compl]))

theorem core_germ :
    GermLimit (bulkMap μ) (germSpace μ u.core)
      (fun n => spinSpace (r.measure n) (lifted (u.coreSites r.limit.1) n)) :=
  germ_regionSites r u.bounded_core u.core_cover

theorem window_germ :
    GermLimit (bulkMap μ) (germSpace μ u.window)
      (fun n => spinSpace (r.measure n) (lifted (u.windowSites r.limit.1) n)) :=
  germ_regionSites r u.bounded u.window_cover

theorem ring_germ :
    GermLimit (bulkMap μ) (germSpace μ u.ring)
      (fun n => spinSpace (r.measure n) (lifted (u.ringSites r.limit.1) n)) :=
  germ_of_region r (u.bounded.subset u.ring_inside) u.ring_cover fun _ _ =>
    .of_forall fun n i _ => u.mem_ringSites _ n i

end Entropy.Planar.Patch
end UniqueCFT
end
