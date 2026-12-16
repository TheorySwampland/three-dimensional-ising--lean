module

public import UniqueCFT.Lattice.Sharp.TileTrace
public import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.Linarith

/-! A single physical tile family works for moving centers and radii.
The family covers the required annulus and has strict clearance on
both sides, including all rounding effects. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open Filter Metric Bornology Sharp QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius box_card_cast
  mem_box_iff_latticeRadius_le)
open scoped Topology

def bandSet (z : Position) (x y q : ℝ) : Set Position :=
  {w | x + q ≤ dist w z ∧ dist w z ≤ y - q}

theorem bandSet_bounded (z : Position) (x y q : ℝ) : IsBounded (bandSet z x y q) :=
  (isBounded_closedBall (x := z) (r := y - q)).subset fun _ hw => mem_closedBall.mpr hw.2

variable {a x y q h : ℝ} {r R d k : ℕ} {o : Site} {z : Position}

structure Near (a : ℝ) (o : Site) (r R d : ℕ) (z : Position) (x y q : ℝ) : Prop where
  positive : 0 < a
  unit : 0 < q
  gap : y - x = 10 * q
  center : dist (latticePoint a o) z ≤ q / 8
  inner : |a * (r : ℝ) - x| ≤ q / 8
  outer : |a * (R : ℝ) - y| ≤ q / 8
  width : |a * (d : ℝ) - 2*q| ≤ q / 8

theorem Near.fits (p : Near a o r R d z x y q) :
    r + 4 * d ≤ R := by
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ p.positive).mp
  push_cast
  linarith only [p.unit, p.gap, (abs_le.mp p.inner).2, (abs_le.mp p.outer).1,
    (abs_le.mp p.width).2]

theorem Near.aspect (p : Near a o r R d z x y q) (hk : y + q ≤ k * q) :
    R ≤ k * d := by
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ p.positive).mp
  rw [Nat.cast_mul, mul_left_comm]
  exact (show a * R ≤ k * q by linarith only [p.unit, (abs_le.mp p.outer).2, hk]).trans
    (mul_le_mul_of_nonneg_left (by linarith only [p.unit, (abs_le.mp p.width).1])
      (Nat.cast_nonneg _))

theorem Near.radial (p : Near a o r R d z x y q) (i : Site) :
    |dist (latticePoint a i) z - a * (latticeRadius (i-o) : ℝ)| ≤ q / 8 := by
  rw [← Observation.site_distance p.positive, dist_comm (latticePoint a i) z,
    dist_comm (latticePoint a i) (latticePoint a o)]
  exact (abs_dist_sub_le _ _ _).trans ((dist_comm _ _).trans_le p.center)

theorem Near.cover (p : Near a o r R d z x y q) (hh : 0 < h) {i : Site}
    (hi : r + d ≤ latticeRadius (i-o)) (hj : latticeRadius (i-o) + d ≤ R) :
    i ∈ sensed (tileSet (bandSet_bounded z x y q) hh) a h := by
  apply sensed_cover _ p.positive hh
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) p.positive.le
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hj) p.positive.le
  rw [Nat.cast_add] at h₁ h₂
  constructor
  · linarith only [h₁, p.unit, (abs_le.mp p.inner).1, (abs_le.mp p.width).1,
      (abs_le.mp (p.radial i)).1]
  linarith only [h₂, p.unit, (abs_le.mp p.outer).2, (abs_le.mp p.width).1,
    (abs_le.mp (p.radial i)).2]

theorem Near.support (p : Near a o r R d z x y q) (hh : 0 < h) (hu : h ≤ q / 8) {i : Site}
    (hi : i ∈ sensed (tileSet (bandSet_bounded z x y q) hh) a h) :
    r < latticeRadius (i-o) ∧ latticeRadius (i-o) < R := by
  obtain ⟨w, ⟨hw, hw'⟩, hd⟩ := sensed_near _ p.positive hh hi
  have hf := abs_le.mp ((abs_dist_sub_le (latticePoint a i) w z).trans hd)
  constructor <;> apply (Nat.cast_lt (α := ℝ)).mp <;>
    apply (mul_lt_mul_iff_right₀ p.positive).mp
  · linarith only [hw, hf.1, p.unit, hu, (abs_le.mp p.inner).2, (abs_le.mp (p.radial i)).2]
  linarith only [hw', hf.2, p.unit, hu, (abs_le.mp p.outer).1, (abs_le.mp (p.radial i)).1]

end UniqueCFT.Report.Collar
end
