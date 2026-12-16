module

public import UniqueCFT.Lattice.Transfer.Extension
import Mathlib.Tactic.Linarith

/-! Compact planar tiles, with a common inward displacement. The
separating lines used in the error bound are independent of that
displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Germ

open Set Metric Bornology

def tile (l η : ℝ) (i : PlaneSite) : Set ℂ := core univ l η i

def patches (s : Finset PlaneSite) (l η : ℝ) := ⋃ i ∈ s, tile l η i

variable {i j : PlaneSite} {l η : ℝ} {x y : ℂ} {U : Set ℂ}

theorem mem_tile : x ∈ tile l η i ↔ dist (lift x) (lift (center l i)) ≤ l / 2 - η :=
  and_iff_right (mem_univ _)

theorem tile_subset (hη : 0 ≤ η) (l : ℝ) (i : PlaneSite) : tile l η i ⊆ tile l 0 i :=
  fun _ hx => mem_tile.mpr ((mem_tile.mp hx).trans (by linarith))

theorem tile_shrink {η' : ℝ} (hη : η ≤ η') (l : ℝ) (i : PlaneSite) :
    tile l η' i ⊆ tile l η i :=
  fun _ hx => mem_tile.mpr ((mem_tile.mp hx).trans (sub_le_sub_left hη _))

theorem tile_separation (hl : 0 < l) (hij : i ≠ j)
    (hx : x ∈ tile l η i) (hy : y ∈ tile l η j) : 2 * η ≤ dist x y := by
  have h := dist_triangle4 (lift (center l i)) (lift x) (lift y) (lift (center l j))
  rw [dist_comm _ (lift x)] at h
  linarith only [h, centers_separated hl hij, mem_tile.mp hx, mem_tile.mp hy, lift_distance x y]

theorem tile_closed (l η : ℝ) (i : PlaneSite) : IsClosed (tile l η i) := by
  have hc : Continuous lift := (LipschitzWith.of_dist_le_mul
    (K := 1) (fun x y => by simpa using lift_distance x y)).continuous
  exact isClosed_univ.inter (isClosed_le (hc.dist continuous_const) continuous_const)

theorem tile_compact (l η : ℝ) (i : PlaneSite) : IsCompact (tile l η i) := by
  apply (isCompact_closedBall (center l i) (2 * (l / 2 - η))).of_isClosed_subset (tile_closed l η i)
  exact fun x hx => mem_closedBall.mpr
    ((dist_of_lift x _).trans (mul_le_mul_of_nonneg_left (mem_tile.mp hx) zero_le_two))

theorem tile_frontier (hs : η < l / 2) (i : PlaneSite) :
    frontier (tile l η i) ⊆ edges (center l i) (l - 2 * η) := by
  let c := center l i
  intro x hx
  have hx' : x ∈ tile l η i := (tile_closed _ _ _).closure_eq ▸ hx.1
  have hd : dist (lift x) (lift c) ≤ l / 2 - η := mem_tile.mp hx'
  have he : dist (lift x) (lift c) = l / 2 - η := by
    apply hd.eq_of_not_lt
    intro h
    have hpos := sub_pos.mpr h
    apply hx.2
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (ball_mem_nhds x hpos)
    intro y hy
    exact mem_tile.mpr ((dist_triangle (lift y) (lift x) (lift c)).trans
      (by linarith only [mem_ball.mp hy, lift_distance y x]))
  have hxy := (dist_lift_le (sub_nonneg.mpr hs.le)).mp hd
  have ha : |x.re - c.re| = l / 2 - η ∨ |x.im - c.im| = l / 2 - η := by
    by_contra! hn
    have hl := lt_of_le_of_ne hxy.1 hn.1
    have hr := lt_of_le_of_ne hxy.2 hn.2
    let t := max |x.re - c.re| |x.im - c.im|
    have hmax := max_lt hl hr
    have hu : dist (lift x) (lift c) ≤ t :=
      (dist_lift_le ((abs_nonneg _).trans (le_max_left _ _))).mpr
        ⟨le_max_left _ _, le_max_right _ _⟩
    exact hmax.not_ge (he ▸ hu)
  have hxre : x.re ∈ Icc (c.re - (l - 2 * η) / 2) (c.re + (l - 2 * η) / 2) :=
    ⟨by linarith [(abs_le.mp hxy.1).1], by linarith [(abs_le.mp hxy.1).2]⟩
  have hxim : x.im ∈ Icc (c.im - (l - 2 * η) / 2) (c.im + (l - 2 * η) / 2) :=
    ⟨by linarith [(abs_le.mp hxy.2).1], by linarith [(abs_le.mp hxy.2).2]⟩
  change x ∈ edges c _
  rcases ha with h | h
  · rcases le_total (x.re - c.re) 0 with h₁ | h₁
    · rw [abs_of_nonpos h₁] at h
      exact Or.inl (Or.inl (Or.inl ⟨_, hxim, Complex.ext (by dsimp; linarith) rfl⟩))
    · rw [abs_of_nonneg h₁] at h
      exact Or.inl (Or.inl (Or.inr ⟨_, hxim, Complex.ext (by dsimp; linarith) rfl⟩))
  · rcases le_total (x.im - c.im) 0 with h₁ | h₁
    · rw [abs_of_nonpos h₁] at h
      exact Or.inl (Or.inr ⟨_, hxre, Complex.ext rfl (by dsimp; linarith)⟩)
    · rw [abs_of_nonneg h₁] at h
      exact Or.inr ⟨_, hxre, Complex.ext rfl (by dsimp; linarith)⟩

theorem patches_compact (s : Finset PlaneSite) (l η : ℝ) : IsCompact (patches s l η) :=
  s.finite_toSet.isCompact_biUnion fun _ _ => tile_compact _ _ _

theorem patches_frontier (s : Finset PlaneSite) (hs : η < l / 2) :
    CurveCover (frontier (patches s l η)) := by
  apply CurveCover.mono _ (s.frontier_biUnion_subset (tile l η))
  exact CurveCover.biUnion _ fun i _ =>
    (edges_cover (center l i) (show 0 < l - 2 * η by linarith)).mono (tile_frontier hs i)

/-- The same finite set of seams works at every sufficiently small
inward displacement. -/
theorem patches_retreat (hU : IsBounded U) (hl : 0 < l) (hs : η < l / 2) :
    patches (cells hU hl) l 0 \ patches (cells hU hl) l η ⊆ thickening η (seams hU hl) := by
  rintro x ⟨hx, hn⟩
  obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp hx
  have hm : x ∉ tile l η i := fun h => hn (mem_iUnion₂.mpr ⟨_, hi, h⟩)
  have hd := mem_tile.mp he
  rw [sub_zero] at hd
  exact thickening_subset_of_subset η (fun _ h => mem_iUnion₂.mpr ⟨_, hi, h⟩)
    (retreat_edge hs hd (not_le.mp (mt mem_tile.mpr hm)))

theorem patches_cover (hU : IsBounded U) (hl : 0 < l) : U ⊆ patches (cells hU hl) l 0 :=
  fun x hx => mem_iUnion₂.mpr
    ⟨_, (mem_cells hU hl).mpr ⟨x, hx, rfl⟩, mem_tile.mpr (by simpa using dist_index hl x)⟩

end UniqueCFT.Narrow.Germ
end
