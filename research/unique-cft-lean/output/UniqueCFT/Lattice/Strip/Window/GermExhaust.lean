module

public import UniqueCFT.Lattice.Strip.Window.OddsTrace
public import UniqueCFT.Lattice.Narrow.Separator
public import UniqueCFT.Entropy.Transfer.GermClosure

/-! Finite volumes may grow arbitrarily quickly. A fixed disk must
eventually be present, while a local observation is specified only at
positive clearance from its seam inside each fixed disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Set Filter Metric QFTModel.Ising3D Likelihood
open Narrow (CurveCover)
open scoped Classical

variable {a : ℕ → ℝ} {S V : ℕ → Finset PlaneSite} {U Γ : Set ℂ}

/-- All lattice points in each fixed physical disk eventually occur. -/
def Exhausts (a : ℕ → ℝ) (V : ℕ → Finset PlaneSite) : Prop :=
  ∀ m : ℕ, ∀ᶠ n in atTop, ∀ i : PlaneSite,
    planarPoint (a n) i ∈ closedBall (0 : ℂ) (m : ℝ) → i ∈ V n

/-- The spatial truncation used by the remote-record estimate. -/
def truncate (a : ℕ → ℝ) (S : ℕ → Finset Site) (m n : ℕ) : Finset Site :=
  (S n).filter (fun i => Narrow.Germ.planePoint (a n) i ∈ closedBall (0 : ℂ) (m : ℝ))

/-- Agreement with a fixed region is tested only on bounded disks. -/
def LocalRead (a : ℕ → ℝ) (S : ℕ → Finset PlaneSite) (U Γ : Set ℂ) : Prop :=
  ∀ (m : ℕ) (d : ℝ), 0 < d → ∀ᶠ n in atTop, ∀ i : PlaneSite,
    planarPoint (a n) i ∈ closedBall (0 : ℂ) (m : ℝ) →
    planarPoint (a n) i ∉ thickening d Γ → (i ∈ S n ↔ planarPoint (a n) i ∈ U)

theorem Exhausts.localRead (hv : Exhausts a V) : LocalRead a V univ ∅ := by
  intro m d _
  filter_upwards [hv m] with n hn
  exact fun i hi _ => iff_of_true (hn i hi) (Set.mem_univ _)

theorem Exhausts.sdiff (hv : Exhausts a V)
    (hr : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ i : PlaneSite,
      planarPoint (a n) i ∉ thickening d Γ → (i ∈ S n ↔ planarPoint (a n) i ∈ U)) :
    LocalRead a (fun n => V n \ S n) Uᶜ Γ := by
  intro m d hd
  filter_upwards [hv m, hr d hd] with n hn he
  intro i hi hs
  rw [Finset.mem_sdiff, he i hs, and_iff_right (hn i hi)]
  rfl

theorem lifted_plane (S : ℕ → Finset PlaneSite) :
    ∀ᶠ n in atTop, ∀ i ∈ lifted S n, i 0 = 0 := by
  refine Eventually.of_forall fun n i hi => ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  rfl

theorem mem_truncate {m n : ℕ} {i : PlaneSite} :
    planeEmbed i ∈ truncate a (lifted S) m n ↔
      i ∈ S n ∧ planarPoint (a n) i ∈ closedBall (0 : ℂ) (m : ℝ) := by
  rw [truncate, Finset.mem_filter, lifted_planePoint, lifted]
  refine and_congr_left fun _ => ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
  exact planeEmbed_injective he ▸ hj

/-- The closed region includes every admissible decision on the seam. -/
def region (U Γ : Set ℂ) := closure U ∪ Γ

def edge (U Γ : Set ℂ) (m : ℕ) :=
  (Γ ∩ closedBall 0 (m : ℝ)) ∪ (region U Γ ∩ sphere 0 (m : ℝ))

theorem edge_cover (hc : CurveCover Γ) (m : ℕ) : CurveCover (edge U Γ m) :=
  (hc.mono inter_subset_left).union ((CurveCover.sphere 0 (m : ℝ)).mono inter_subset_right)

theorem region_closed (hc : IsClosed Γ) : IsClosed (region U Γ) :=
  isClosed_closure.union hc

theorem edge_le (m : ℕ) : edge U Γ m ⊆ region U Γ ∩ closedBall 0 (m : ℝ) := by
  rintro z (⟨hg,hb⟩ | ⟨hr,hs⟩)
  · exact ⟨Or.inr hg, hb⟩
  · exact ⟨hr, sphere_subset_closedBall hs⟩

theorem interior_of_region {z : ℂ} (hf : frontier U ⊆ Γ)
    (hz : z ∈ region U Γ) (hn : z ∉ Γ) : z ∈ interior U := by
  by_contra hh
  exact hn (hf ⟨hz.resolve_right hn,hh⟩)

theorem frontier_cut (hf : frontier U ⊆ Γ) (hc : IsClosed Γ) (m : ℕ) :
    frontier (region U Γ ∩ closedBall 0 (m : ℝ)) ⊆ edge U Γ m := by
  rintro z ⟨hz, hn⟩
  rw [((region_closed hc).inter isClosed_closedBall).closure_eq] at hz
  by_contra he
  have hg : z ∉ Γ := fun h => he (Or.inl ⟨h,hz.2⟩)
  have hs : z ∉ sphere 0 (m : ℝ) := fun h => he (Or.inr ⟨hz.1,h⟩)
  have hb : z ∈ ball 0 (m : ℝ) := mem_ball.mpr
    ((mem_closedBall.mp hz.2).lt_of_ne fun h => hs (mem_sphere.mpr h))
  apply hn
  rw [interior_inter]
  exact ⟨interior_mono (subset_closure.trans subset_union_left)
    (interior_of_region hf hz.1 hg), interior_maximal ball_subset_closedBall isOpen_ball hb⟩

theorem disk_clearance (hc : IsClosed Γ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ closedBall (0 : ℂ) (m : ℝ), z ∈ thickening η Γ →
      z ∈ thickening δ (Γ ∩ closedBall 0 (m : ℝ)) := by
  let B := closedBall (0 : ℂ) (m : ℝ)
  have hd : Disjoint (B \ thickening δ (Γ ∩ B)) Γ := by
    exact Set.disjoint_left.mpr fun _ hx hg =>
      hx.2 (self_subset_thickening hδ _ ⟨hg,hx.1⟩)
  obtain ⟨η, hη, hs⟩ := hd.exists_thickenings
    ((isCompact_closedBall _ _).diff isOpen_thickening) hc
  refine ⟨η, hη, fun z hz hnear => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp hs (self_subset_thickening hη _ ⟨hz,h⟩) hnear

end UniqueCFT.StripWindow.Germ
end
