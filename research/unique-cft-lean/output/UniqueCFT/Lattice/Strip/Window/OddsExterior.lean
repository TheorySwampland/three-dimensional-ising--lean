module

public import UniqueCFT.Lattice.Strip.Window.OddsPatch
public import UniqueCFT.Lattice.Strip.Window.GermExterior

/-! An unbounded far record causes only one change in the four-kernel
proof. Adding a bounded record to a truncated exterior amounts to
enlarging the truncation and deleting a smaller bounded record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Filter QFTModel.Ising3D Coupling

variable {a : ℕ → ℝ} {l : ℝ} {V S E U : ℕ → Finset PlaneSite}
    {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

namespace StripWindow.Likelihood.RegularRecord

theorem traced_union_exterior (hs : RegularRecord a S) (hu : RegularRecord a U)
    (hv : Germ.Exhausts a V) (r : UniqueCFT.Transfer.Realization ν p a μ) :
    Traced r (fun n => S n ∪ (V n \ U n)) := by
  have hv' : Germ.Exhausts a (fun n => S n ∪ V n) := by
    intro m
    filter_upwards [hv m] with n hn
    exact fun i hi => Finset.mem_union_right _ (hn i hi)
  have he : (fun n => S n ∪ (V n \ U n)) =
      (fun n => (S n ∪ V n) \ (U n \ S n)) := by
    funext n
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [he]
  exact hv'.traced_sdiff r (hu.sdiff hs)

theorem piece_tests_exterior (hs : RegularRecord a S) (he : RegularRecord a E)
    (hu : RegularRecord a U) (hv : Germ.Exhausts a V)
    (r : UniqueCFT.Transfer.Realization ν p a μ) (hl : 0 < l) (I : Finset PlaneSite) :
    PieceTests a l I S E (fun n => V n \ U n) (Traced r) := by
  intro J _ i _ _ δ _ hd
  have hp : RegularRecord a (squarePins a l J S E) := (hs.pieces hl J).union he
  have hx := hp.inner hl hd i
  have hy := hp.outer hl i
  exact ⟨((hs.piece hl i).union hx).traced r, hx.traced r, hy.traced r,
    hy.traced_union_exterior hu hv r⟩

end StripWindow.Likelihood.RegularRecord

namespace Entropy.Planar.Patch

open StripWindow.Likelihood UniqueCFT.Transfer Entropy.Kosaki

variable (u : Patch) (r : UniqueCFT.Transfer.Realization ν p a μ)

/-- Both the ring and the retained exterior are kept, even when the
truncating volume temporarily omits some sites of the window. -/
theorem exterior_germ (hv : StripWindow.Germ.Exhausts a V) :
    GermLimit (bulkMap μ) (germSpace μ u.coreᶜ)
      (fun n => spinSpace (r.measure n)
        (lifted (fun n => u.ringSites r.limit.1 n ∪ u.outerSites r.limit.1 V n) n)) := by
  have hv' : StripWindow.Germ.Exhausts a (fun n => V n ∪ u.windowSites r.limit.1 n) := by
    intro m
    filter_upwards [hv m] with n hn
    exact fun i hi => Finset.mem_union_left _ (hn i hi)
  have he : (fun n => u.ringSites r.limit.1 n ∪ u.outerSites r.limit.1 V n) =
      (fun n => (V n ∪ u.windowSites r.limit.1 n) \ u.coreSites r.limit.1 n) := by
    funext n
    ext i
    have hc : i ∈ u.coreSites r.limit.1 n → i ∈ u.windowSites r.limit.1 n :=
      fun hi => u.coreSites_subset _ n hi
    simp only [ringSites, outerSites, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [he]
  intro v x ht
  exact hv'.limit_compl r u.core_cover (.of_forall (u.mem_coreSites r.limit.1)) ht

theorem exterior_recovery (hv : StripWindow.Germ.Exhausts a V) :
    GermRecovery (bulkMap μ) (germSpace μ u.coreᶜ)
      (fun n => spinSpace (r.measure n)
        (lifted (fun n => u.ringSites r.limit.1 n ∪ u.outerSites r.limit.1 V n) n)) :=
  GermLimit.recovery (u.exterior_germ r hv)

theorem exterior_tests (hv : StripWindow.Germ.Exhausts a V)
    (hl : 0 < l) (I : Finset PlaneSite) :
    PieceTests a l I (u.coreSites r.limit.1) (u.ringSites r.limit.1)
      (u.outerSites r.limit.1 V) (Traced r) :=
  (u.core_regular r.limit.1).piece_tests_exterior (u.ring_regular r.limit.1)
    (u.window_regular r.limit.1) hv r hl I

/-- The full core conditional likelihood on the coupled infinite spin
law, with any exhausting sequence of exterior records. -/
theorem exterior_ratio (hv : StripWindow.Germ.Exhausts a V) :
    AlongRatio ν (law μ) (sample r) (u.coreSites r.limit.1)
      (u.ringSites r.limit.1) (u.outerSites r.limit.1 V) ∧
    ∃ C : ℝ, 1 ≤ C ∧ Bounded (planeLaw ν) (u.coreSites r.limit.1) (u.outerSites r.limit.1 V) C := by
  obtain ⟨l, hl, hf⟩ := u.outer_far r.limit.1 V
  exact (u.exterior_tests r hv hl (Narrow.Germ.cells u.bounded_core.closure hl)).ratio_and_bounds
    u.bounded_core.closure hl (.of_forall hf) (u.core_near r.limit.1)

end Entropy.Planar.Patch
end UniqueCFT
end
