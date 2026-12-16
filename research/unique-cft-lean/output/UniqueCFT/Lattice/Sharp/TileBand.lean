module

public import UniqueCFT.Lattice.Sharp.TileFamily
public import UniqueCFT.Lattice.Narrow.GermSeparation
import Mathlib.Tactic.Linarith

/-!
# Fitting the volume report inside a separating cube

The exact separating surface is the one used by the planar germ cover.
All sensed sites lie strictly inside it. The full physical cells stay in
the designated annulus, even at a cell or lattice boundary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Metric Bornology QFTModel.Ising3D Narrow.Germ
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius translationSite)

/-- Lattice width of one quarter of the reporting band. -/
def margin (a η : ℝ) : ℕ := ⌊(η / 256) / a⌋₊

/-- A fixed physical annulus selecting the observation cells. -/
def band (l η : ℝ) (i : PlaneSite) : Set Position :=
  {x | l / 2 - η / 2 - 7 * η / 512 ≤ dist x (lift (center l i)) ∧
    dist x (lift (center l i)) ≤ l / 2 - η / 2 - η / 512}

theorem band_bounded (l η : ℝ) (i : PlaneSite) : IsBounded (band l η i) :=
  (isBounded_closedBall (x := lift (center l i)) (r := l / 2 - η / 2 - η / 512)).subset
    (fun _ hx => mem_closedBall.mpr hx.2)

/-- Fixed labels, independent of the lattice mesh. -/
def bandLabels (l η : ℝ) (i : PlaneSite) {h : ℝ} (hh : 0 < h) :=
  tileSet (band_bounded l η i) hh

variable {a h l η : ℝ} {i : PlaneSite} {j : Site}

theorem margin_bounds (ha : 0 < a) (hη : 0 < η) :
    η / 256 - a ≤ a * margin a η ∧ a * margin a η ≤ η / 256 := by
  have h := (div_lt_iff₀' ha).mp (Nat.lt_floor_add_one ((η / 256) / a))
  refine ⟨?_, (le_div_iff₀' ha).mp (Nat.floor_le (div_nonneg (by positivity) ha.le))⟩
  unfold margin
  linarith

theorem margin_gap (ha : 0 < a) (hη : 0 < η) (hm : a ≤ η / 8192) :
    4 * margin a η ≤ gap a η ∧ gap a η ≤ 32 * margin a η := by
  have h := margin_bounds ha hη
  have hg := gap_bounds ha hη (by linarith)
  constructor <;> apply (Nat.cast_le (α := ℝ)).mp <;> apply (mul_le_mul_iff_right₀ ha).mp <;>
    push_cast <;> linarith

theorem margin_radius (ha : 0 < a) (hη : 0 < η) (hs : η < l / 10) (hm : a ≤ η / 8192) :
    4 * margin a η ≤ radius a l η ∧
    radius a l η ≤ (ratio l η * 32) * margin a η := by
  constructor
  · apply (Nat.cast_le (α := ℝ)).mp
    apply (mul_le_mul_iff_right₀ ha).mp
    push_cast
    linarith [(radius_bounds ha hη hs).1, (margin_bounds ha hη).2]
  · rw [mul_assoc]
    exact (radius_ratio ha hη hs (by linarith)).trans
      (Nat.mul_le_mul_left _ (margin_gap ha hη hm).2)

/-- The assigned labels cover all required middle sites, including
both extremal lattice layers of the reporting region. -/
theorem band_covers (ha : 0 < a) (hη : 0 < η) (hs : η < l / 10) (hm : a ≤ η / 8192)
    (hh : 0 < h) (hl : radius a l η - 4 * margin a η + margin a η ≤
      latticeRadius (j - origin a l i))
    (hu : latticeRadius (j - origin a l i) + margin a η ≤ radius a l η) :
    j ∈ sensed (bandLabels l η i hh) a h := by
  apply sensed_cover (band_bounded l η i) ha hh
  have hr := radius_bounds ha hη hs
  have hd := margin_bounds ha hη
  have he := abs_le.mp (radial_error ha l i j)
  have hl' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl) ha.le
  have hu' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu) ha.le
  rw [Nat.cast_add, Nat.cast_sub (margin_radius ha hη hs hm).1] at hl'
  rw [Nat.cast_add] at hu'
  push_cast at hl'
  constructor <;> linarith

theorem band_support (hh : 0 < h) (hd : h ≤ η / 2048)
    {x : Position} (hx : translationSite h x ∈ bandLabels l η i hh) :
    x ∈ shell l η i ∧ dist x (lift (center l i)) ≤ l / 2 - η / 2 - η / 1024 := by
  obtain ⟨y, ⟨hy, hy'⟩, he⟩ := (mem_tileSet (band_bounded l η i) hh).mp hx
  have hxy : dist x y ≤ h := by
    rw [dist_comm]
    refine (dist_pi_le_iff hh.le).mpr fun k => ?_
    have eq := congrFun he k
    change ⌊y k / h⌋ = ⌊x k / h⌋ at eq
    obtain ⟨h₁, h₂⟩ := Int.floor_eq_iff.mp eq
    obtain ⟨h₃, h₄⟩ := Int.floor_eq_iff.mp (rfl : ⌊x k / h⌋ = ⌊x k / h⌋)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(le_div_iff₀' hh).mp h₁, (div_lt_iff₀' hh).mp h₂,
      (le_div_iff₀' hh).mp h₃, (div_lt_iff₀' hh).mp h₄]
  have he' := abs_le.mp ((abs_dist_sub_le x y (lift (center l i))).trans hxy)
  change (l / 2 - 3 * η / 4 ≤ _ ∧ _ ≤ l / 2 - η / 4) ∧ _
  constructor
  · constructor <;> linarith
  · linarith

theorem band_sensed (ha : 0 < a) (hη : 0 < η) (hs : η < l / 10) (hm : a ≤ η / 8192)
    (hh : 0 < h) (hd : h ≤ η / 2048) (hj : j ∈ sensed (bandLabels l η i hh) a h) :
    latticePoint a j ∈ shell l η i ∧ latticeRadius (j - origin a l i) < radius a l η := by
  obtain ⟨hx, hy⟩ := band_support hh hd ((mem_sensed _ ha hh).mp hj)
  refine ⟨hx, ?_⟩
  apply (Nat.cast_lt (α := ℝ)).mp
  apply (mul_lt_mul_iff_right₀ ha).mp
  linarith [(radius_bounds ha hη hs).1, (abs_le.mp (radial_error ha l i j)).1]

end UniqueCFT.Sharp

end
