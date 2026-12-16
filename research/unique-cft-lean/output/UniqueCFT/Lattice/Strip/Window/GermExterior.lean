module

public import UniqueCFT.Lattice.Strip.Window.GermCut
public import UniqueCFT.Lattice.Strip.Window.GermRecord
public import UniqueCFT.Lattice.Transfer.Far

/-! Strong limits for planar observations specified on bounded disks.
The approximation at infinity is uniform over the finite volumes, so
both the full observation and the exterior of a bounded update use the
original coupling and the same mesh sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Set Filter Metric MeasureTheory QFTModel.Ising3D Likelihood Entropy.Kosaki
open UniqueCFT.Transfer
open Narrow (CurveCover)
open scoped Classical

variable {a : ℕ → ℝ} {S V : ℕ → Finset PlaneSite} {U Γ : Set ℂ}
    {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

theorem LocalRead.limit (h : LocalRead a S U Γ)
    (r : UniqueCFT.Transfer.Realization ν p a μ) (hc : IsClosed Γ)
    (hg : CurveCover Γ) (hf : frontier U ⊆ Γ) :
    GermLimit (bulkMap μ) (germSpace μ (region U Γ))
      (fun n => spinSpace (r.measure n) (lifted S n)) := by
  let B (m : ℕ) := germSpace μ (region U Γ ∩ closedBall 0 (m : ℝ))
  let L (m n : ℕ) := spinSpace (r.measure n) (truncate a (lifted S) m n)
  have hmono : Monotone B := by
    intro j k hjk
    exact lpMeas_mono _ (Coupling.localGerm_mono (fun _ hx => ⟨hx.1,
      closedBall_subset_closedBall (Nat.cast_le.mpr hjk) hx.2⟩))
  have hfull : (⨆ j, B j).topologicalClosure = germSpace μ (region U Γ) :=
    (Coupling.lp_localGerm μ.toMeasure (region U Γ)).symm
  obtain ⟨D, hd, hfar⟩ := r.far_test (lifted S) (lifted_plane S)
  intro u x hu
  exact GermLimit.of_exhaustion (N := B) (L := L) (J := bulkMap μ)
    (Q := fun n => spinSpace (r.measure n) (lifted S n)) hd hmono hfull
    (h.germ_limit_cut r hc hg hf) hfar (x := x) (u := u) hu

theorem Exhausts.full (hv : Exhausts a V) (r : UniqueCFT.Transfer.Realization ν p a μ) :
    GermLimit (bulkMap μ) (germSpace μ Set.univ)
      (fun n => spinSpace (r.measure n) (lifted V n)) := by
  have he : region Set.univ ∅ = Set.univ := by simp [region]
  intro u x hu
  simpa only [he] using hv.localRead.limit r isClosed_empty CurveCover.empty (by simp)
    (x := x) (u := u) hu

theorem Exhausts.traced (hv : Exhausts a V) (r : UniqueCFT.Transfer.Realization ν p a μ) :
    Traced r V := ⟨_, hv.full r⟩

theorem Exhausts.traced_sdiff (hv : Exhausts a V)
    (r : UniqueCFT.Transfer.Realization ν p a μ) (hs : RegularRecord a S) :
    Traced r (fun n => V n \ S n) := by
  obtain ⟨U, Γ, _, hc, hg, hf, he⟩ := hs
  exact ⟨region Uᶜ Γ, (hv.sdiff he).limit r hc.isClosed hg (by rwa [frontier_compl])⟩

/-- A genuine spatial cut has exactly the complement germ. Taking
the closure, including its seam, leaves that sigma-algebra unchanged. -/
theorem Exhausts.limit_compl (hv : Exhausts a V)
    (r : UniqueCFT.Transfer.Realization ν p a μ) (hf : CurveCover (frontier U))
    (he : ∀ᶠ n in atTop, ∀ i, i ∈ S n ↔ planarPoint (a n) i ∈ U) :
    GermLimit (bulkMap μ) (germSpace μ Uᶜ)
      (fun n => spinSpace (r.measure n) (lifted (fun n => V n \ S n) n)) := by
  have hr : LocalRead a (fun n => V n \ S n) Uᶜ (frontier U) :=
    hv.sdiff (fun _ _ => he.mono fun _ hn i _ => hn i)
  have heq : region Uᶜ (frontier U) = closure Uᶜ := by
    rw [region, union_eq_left]
    rw [← frontier_compl U]
    exact frontier_subset_closure
  have hP : germSpace μ (region Uᶜ (frontier U)) = germSpace μ Uᶜ := by
    rw [heq, germSpace, Coupling.localGerm_closure, germSpace]
  intro u x hu
  simpa only [hP] using hr.limit r isClosed_frontier hf (by rw [frontier_compl])
    (x := x) (u := u) hu

theorem limit_of_spin {U : Set ℂ} (r : UniqueCFT.Transfer.Realization ν p a μ)
    (h : GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (lifted S n))) :
    Limit r.measure (Coupling.limit_law μ) (germSpace μ U) S :=
  Limit.of_spin (hσ := r.measure) (hX := Coupling.limit_law μ) h

theorem Exhausts.limit (hv : Exhausts a V) (r : UniqueCFT.Transfer.Realization ν p a μ) :
    Limit r.measure (Coupling.limit_law μ) (germSpace μ univ) V :=
  limit_of_spin r (hv.full r)

theorem Exhausts.limit_sdiff (hv : Exhausts a V)
    (r : UniqueCFT.Transfer.Realization ν p a μ) (hs : RegularRecord a S) :
    ∃ U : Set ℂ, Limit r.measure (Coupling.limit_law μ) (germSpace μ U) (fun n => V n \ S n) := by
  obtain ⟨U, hu⟩ := hv.traced_sdiff r hs
  exact ⟨U, limit_of_spin r hu⟩

end UniqueCFT.StripWindow.Germ
end
