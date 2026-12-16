module

public import UniqueCFT.Lattice.Strip.Window.OddsCut
public import UniqueCFT.Lattice.Narrow.GermSites
import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cubic separators of the lifted plane records. The physical center
is fixed in the original lattice frame. When the inner record is empty,
a center displaced in the time direction separates it from every point
of the plane, including the whole conditioning record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

/-- Sup distance to the fixed center of one square of side l. -/
def squareDist (a l : ℝ) (i j : PlaneSite) : ℝ :=
  dist (latticePoint a (planeEmbed j)) (Germ.lift (Germ.center l i))

theorem squareDist_eq (a l : ℝ) (i j : PlaneSite) :
    squareDist a l i j =
      dist (Germ.lift (a • Sweep.position (1, 0) j)) (Germ.lift (Germ.center l i)) := by
  have he := Germ.lift_planePoint (x := planeEmbed j) a rfl
  rw [Germ.planePoint, point_plane] at he
  rw [squareDist, he]

private theorem empty_separation (R : ℕ) (i : PlaneSite) :
    R ≤ latticeRadius (planeEmbed i - (![R, 0, 0] : Site)) := by
  have h := Finset.le_sup (f := fun j : Fin 3 =>
    ((planeEmbed i - (![R, 0, 0] : Site)) j).natAbs) (Finset.mem_univ 0)
  simpa only [latticeRadius, Pi.sub_apply, planeEmbed, Matrix.cons_val_zero, zero_sub, Int.natAbs_neg,
    Int.natAbs_natCast] using h

variable {a : ℕ → ℝ} {l δ : ℝ} {A B : ℕ → Finset PlaneSite}

private theorem gap_tendsto (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < a n) (hd : 0 < δ) :
    Tendsto (fun n => Germ.gap (a n) δ) atTop atTop := by
  have h : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ha, hp⟩
  have ht := (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop
    (show 0 < δ / 16 by positivity)
  simp only [Function.comp_def, ← div_eq_mul_inv] at ht
  exact tendsto_nat_floor_atTop.comp ht

/-- The square of side 3l around an l-cell leaves a margin on both sides.
The lattice gap diverges for each fixed deletion width. -/
theorem cubic_of_square (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < a n)
    (i : PlaneSite) (hd : 0 < δ) (hs : δ < 3 * l / 10)
    (h : ∀ᶠ n in atTop, (A n).Nonempty →
      (∀ j ∈ A n, squareDist (a n) l i j ≤ 3 * l / 2 - δ) ∧
      ∀ j ∈ B n, 3 * l / 2 ≤ squareDist (a n) l i j) :
    Nonempty (UniqueCFT.Transfer.CubicSeparation (lifted A) (lifted B)) := by
  have hl : 0 < l := by linarith
  let r n := Germ.radius (a n) (3 * l) δ
  let g n := Germ.gap (a n) δ
  let center n : Site :=
    if (A n).Nonempty then Germ.origin (a n) l i else ![↑(r n + g n), 0, 0]
  refine ⟨⟨center, r, g, Germ.ratio (3 * l) δ, Nat.ceil_pos.mpr (by positivity),
    gap_tendsto ha hp hd, ?_⟩⟩
  filter_upwards [hp, ha.eventually_le_const (show 0 < δ / 64 by positivity), h] with n hn hm hx
  refine ⟨Germ.radius_ratio hn hd hs hm, ?_, ?_⟩
  · intro x hx'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
    have he : (A n).Nonempty := ⟨j, hj⟩
    simp only [center, ite_eq_left he]
    have hu := (hx he).1 j hj
    unfold squareDist at hu
    apply (Nat.cast_le (α := ℝ)).mp
    apply (mul_le_mul_iff_right₀ hn).mp
    rw [Nat.cast_add, mul_add]
    unfold r g
    linarith only [hu, hm, hd, (abs_le.mp (Germ.radial_error hn l i (planeEmbed j))).1,
      (Germ.gap_bounds hn hd hm).2, (Germ.radius_bounds hn hd hs).1]
  · intro x hx'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'
    by_cases he : (A n).Nonempty
    · simp only [center, ite_eq_left he]
      have hu := (hx he).2 j hj
      unfold squareDist at hu
      apply (Nat.cast_le (α := ℝ)).mp
      apply (mul_le_mul_iff_right₀ hn).mp
      rw [Nat.cast_add, mul_add]
      unfold r g
      linarith only [hu, hm, hd, (abs_le.mp (Germ.radial_error hn l i (planeEmbed j))).2,
        (Germ.gap_bounds hn hd hm).2, (Germ.radius_bounds hn hd hs).2]
    · simp only [center, ite_eq_right he]
      exact empty_separation _ _

end UniqueCFT.StripWindow.Likelihood
end
