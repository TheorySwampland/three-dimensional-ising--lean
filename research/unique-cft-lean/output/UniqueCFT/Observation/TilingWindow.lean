module

public import UniqueCFT.Observation.TilingMirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical localization box of an ordinary cell is covered entirely
by the grid patch. Reflection acts on its cells by the integer involution
away from the grid hyperplanes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

/-- Physical center of a grid cell with mesh r. -/
def center (r : ℝ) (z : Index) : Space := fun i => (z i + 1 / 2 : ℝ) * r

/-- Closed localization box of radius M times the mesh. -/
def Window (r : ℝ) (M : ℕ) (z : Index) : Set Space :=
  {x | ∀ i, |x i - center r z i| ≤ M * r}

/-- Coordinate reflection in the plane through the cell center. -/
def reflect (a : Fin 3) (r : ℝ) (z : Index) (x : Space) : Space :=
  fun i => if i = a then 2 * center r z i - x i else x i

/-- Exclude all mesh hyperplanes when transporting half-open cells. -/
def OffGrid (r : ℝ) (x : Space) : Prop := ∀ i, ∀ n : ℤ, x i ≠ n * r

variable {N M K : ℕ} {x : Space} {r : ℝ} {z w : Index}

@[simp] theorem reflect_twice (a : Fin 3) (r : ℝ) (z : Index) (x : Space) :
    reflect a r z (reflect a r z x) = x := by
  funext i
  unfold reflect
  split <;> ring

theorem reflect_center (a : Fin 3) (r : ℝ) (z w : Index) :
    reflect a r z (center r w) = center r (mirrorIndex a z w) := by
  funext i
  unfold reflect center mirrorIndex
  split <;> push_cast <;> ring

theorem reflect_mem_window (a : Fin 3) (hx : x ∈ Window r M z) :
    reflect a r z x ∈ Window r M z := by
  intro i
  unfold reflect
  split
  · rw [show 2 * center r z i - x i - center r z i = -(x i - center r z i) by ring, abs_neg]
    exact hx i
  · exact hx i

theorem OffGrid.reflect (h : OffGrid r x) (a : Fin 3) (z : Index) :
    OffGrid r (Tiling.reflect a r z x) := by
  intro i n hn
  unfold Tiling.reflect center at hn
  split at hn
  · apply h i (2 * z i + 1 - n)
    push_cast
    linarith
  · exact h i n hn

theorem locate_near (hr : 0 < r) (hx : x ∈ Window r M z) : Near z M (locate r x) := by
  intro i
  have ht : x ∈ tile r (locate r x) := (locate_eq_iff hr).mp rfl
  obtain ⟨hl, hu⟩ := ht i
  obtain ⟨ha, hb⟩ := abs_le.mp (hx i)
  unfold center at ha hb
  have h₁ : z i - (M : ℤ) - 1 < locate r x i := by
    apply Int.cast_lt (R := ℝ) |>.mp
    apply (mul_lt_mul_iff_left₀ hr).mp
    push_cast
    linarith
  have h₂ : locate r x i < z i + (M : ℤ) + 1 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    apply (mul_lt_mul_iff_left₀ hr).mp
    push_cast
    linarith
  omega

/-- Off the faces a reflected cell has exactly the reflected grid index. -/
theorem reflect_mem_tile (a : Fin 3) (z : Index) (hx : x ∈ tile r w) (hoff : OffGrid r x) :
    reflect a r z x ∈ tile r (mirrorIndex a z w) := by
  intro i
  have hh := (hx i).2
  have hl := ((hx i).1).lt_of_ne (hoff i (w i)).symm
  unfold reflect mirrorIndex center
  split
  · push_cast
    constructor <;> linarith
  · exact hx i

theorem locate_reflect (a : Fin 3) (z : Index) (hr : 0 < r) (hoff : OffGrid r x) :
    locate r (reflect a r z x) = mirrorIndex a z (locate r x) :=
  (locate_eq_iff hr).mpr (reflect_mem_tile a z ((locate_eq_iff hr).mp rfl) hoff)

/-- Membership in the physical window forces every contributing cell to
belong to the same discrete patch, even at a layer interface. -/
theorem inPatch_of_tile (hN : 0 < N) (c : ↥(grid N K)) (ho : c.val.2 ∈ ordinary N M c.val.1)
    (u : ↥(grid N K)) (hx : x ∈ Window (width N c.val.1) M c.val.2)
    (hu : x ∈ tile (width N u.val.1) u.val.2) : InPatch c M u := by
  have hn := locate_near (width_pos hN _) hx
  have hl := near_mem_layer ho (hn.mono (show M ≤ 5 * M by omega))
  have hc := (locate_mem_layer hN _).mp hl
  have he := region_index_unique (tile_subset_region hN (mem_grid.mp u.property).2 hu) hc
  refine ⟨he, ?_⟩
  rw [he] at hu
  rw [(locate_eq_iff (width_pos hN _)).mpr hu] at hn
  exact hn

/-- The actual grid permutation realizes reflection on each tile intersected
with the localization window, away from grid faces. -/
theorem gridMirror_tile_iff (hN : 0 < N) (a : Fin 3) (c : ↥(grid N K))
    (ho : c.val.2 ∈ ordinary N M c.val.1) (u : ↥(grid N K))
    (hx : x ∈ Window (width N c.val.1) M c.val.2) (hoff : OffGrid (width N c.val.1) x) :
    reflect a (width N c.val.1) c.val.2 x ∈
      tile (width N (gridMirror a c ho u).val.1) (gridMirror a c ho u).val.2 ↔
    x ∈ tile (width N u.val.1) u.val.2 := by
  have forward (v : ↥(grid N K)) (y : Space)
      (hy : y ∈ Window (width N c.val.1) M c.val.2)
      (ho' : OffGrid (width N c.val.1) y)
      (hv : y ∈ tile (width N v.val.1) v.val.2) :
      reflect a (width N c.val.1) c.val.2 y ∈
        tile (width N (gridMirror a c ho v).val.1) (gridMirror a c ho v).val.2 := by
    have hp := inPatch_of_tile hN c ho v hy hv
    rw [gridMirror_patch a c ho v hp]
    rw [hp.1] at hv
    exact reflect_mem_tile a c.val.2 hv ho'
  refine ⟨fun h => ?_, forward u x hx hoff⟩
  have he : gridMirror a c ho (gridMirror a c ho u) = u :=
    Subtype.ext (patchMirror_twice _ _ _ _)
  simpa only [reflect_twice, he] using
    forward _ _ (reflect_mem_window a hx) (hoff.reflect a c.val.2) h

end UniqueCFT.Observation.Tiling
end
