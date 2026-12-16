module

public import UniqueCFT.Lattice.Narrow.Separator
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.Normed.Module.Connected

/-! Removing a band from the common spin record leaves two separated
groups. As the width decreases, the retained sets exhaust the record
up to a null set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Separator

open Set Metric MeasureTheory Bornology Filter
open scoped Topology

variable {A B : Set ℂ} {r δ : ℝ} (s : Separator A B r)

/-- The portion of W retained after deleting an open tube. -/
def kept (W : Set ℂ) (δ : ℝ) := W \ thickening δ (frontier s.region)

/-- The part of the common record assigned to the bounded side. -/
def left (W : Set ℂ) (δ : ℝ) := s.kept W δ ∩ s.region

/-- The part assigned to the other side. -/
def right (W : Set ℂ) (δ : ℝ) := s.kept W δ \ s.region

theorem split (W : Set ℂ) (δ : ℝ) :
    s.left W δ ∪ s.right W δ = s.kept W δ := by
  unfold left right
  grind

theorem disjoint (W : Set ℂ) (δ : ℝ) : Disjoint (s.left W δ) (s.right W δ) :=
  Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2

theorem measurable_left {W : Set ℂ} (hW : MeasurableSet W) (δ : ℝ) :
    MeasurableSet (s.left W δ) :=
  (hW.diff isOpen_thickening.measurableSet).inter s.open_region.measurableSet

theorem measurable_right {W : Set ℂ} (hW : MeasurableSet W) (δ : ℝ) :
    MeasurableSet (s.right W δ) :=
  (hW.diff isOpen_thickening.measurableSet).diff s.open_region.measurableSet

/-- If the ball around a retained point is disjoint from the frontier,
connectedness forces it to stay entirely on its original side. -/
theorem ball_subset {x : ℂ} (hx : x ∈ s.region)
    (hh : x ∉ thickening δ (frontier s.region)) (hδ : 0 < δ) :
    ball x δ ⊆ s.region := by
  apply (convex_ball x δ).isPreconnected.subset_of_closure_inter_subset
    s.open_region ⟨x, mem_ball_self hδ, hx⟩
  rintro z ⟨hz, hzx⟩
  by_contra hn
  have hfront : z ∈ frontier s.region := by
    rw [s.open_region.frontier_eq]
    exact ⟨hz, hn⟩
  exact hh (mem_thickening_iff.mpr ⟨z, hfront, by rwa [dist_comm]⟩)

/-- Every member of the two left regions is separated from every member
of the two right regions, including the original unbounded endpoint. -/
theorem separated (W : Set ℂ) (hδ : 0 < δ) (hr : δ ≤ r)
    {x y : ℂ} (hx : x ∈ A ∪ s.left W δ) (hy : y ∈ B ∪ s.right W δ) :
    δ ≤ dist x y := by
  have hl : x ∈ s.region := hx.elim (fun ha => s.inside ha) (fun hm => hm.2)
  have hright : y ∉ s.region := hy.elim (fun hb => s.outside hb) (fun hm => hm.2)
  have hn : x ∉ thickening δ (frontier s.region) := by
    rcases hx with ha | hw
    · intro hh
      obtain ⟨z, hz, hd⟩ := mem_thickening_iff.mp hh
      exact hd.not_ge (hr.trans (s.buffer x (Or.inl ha) z hz))
    · exact hw.1.2
  exact le_of_not_gt fun h => hright (s.ball_subset hl hn hδ
    (mem_ball.mpr ((dist_comm y x).trans_lt h)))

theorem kept_antitone (W : Set ℂ) : Antitone (s.kept W) :=
  fun _ _ h _ hx => ⟨hx.1, fun he => hx.2 (thickening_mono h _ he)⟩

theorem kept_exhaustion (W : Set ℂ) :
    (⋃ δ > (0 : ℝ), s.kept W δ) = W \ frontier s.region := by
  have he := closure_eq_iInter_thickening (frontier s.region)
  rw [isClosed_frontier.closure_eq] at he
  ext x
  constructor
  · intro hx
    obtain ⟨d, hd, hm, hn⟩ := mem_iUnion₂.mp hx
    exact ⟨hm, fun h => hn (mem_iInter₂.mp (he ▸ h) d hd)⟩
  · rintro ⟨hw, hn⟩
    rw [he, mem_iInter₂] at hn
    push Not at hn
    obtain ⟨d, hd, h⟩ := hn
    exact mem_iUnion₂.mpr ⟨d, hd, hw, h⟩

theorem kept_ae (W : Set ℂ) : (⋃ δ > (0 : ℝ), s.kept W δ) =ᵐ[volume] W := by
  rw [s.kept_exhaustion]
  filter_upwards [compl_mem_ae_iff.mpr s.null] with x hx
  exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

theorem band_volume_tendsto :
    Tendsto (fun δ => volume (thickening δ (frontier s.region))) (𝓝[>] 0) (𝓝 0) := by
  have hb : IsBounded (frontier s.region) := s.bounded.closure.subset frontier_subset_closure
  rw [← s.null]
  exact tendsto_measure_thickening_of_isClosed
    ⟨1, zero_lt_one, hb.thickening.measure_lt_top.ne⟩ isClosed_frontier

end UniqueCFT.Narrow.Separator
end
