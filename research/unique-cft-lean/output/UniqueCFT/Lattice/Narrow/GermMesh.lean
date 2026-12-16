module

public import UniqueCFT.Lattice.Narrow.GermShell
public import UniqueCFT.Lattice.Transfer.Shell
public import NonzeroQFT.EuclideanCutoff
import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.Linarith

/-! Rounding the center, radius and buffer to integer lattice units. The
entire discrete band of shells lies in the prescribed physical annulus.
The buffer diverges as the mesh shrinks, at fixed retreat width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Germ

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius translationSite norm_latticePoint_translationSite_sub_le)

def origin (a l : ℝ) (i : PlaneSite) : Site := translationSite a (lift (center l i))

def radius (a l η : ℝ) : ℕ := ⌊(l / 2 - η / 2) / a⌋₊

def gap (a η : ℝ) : ℕ := ⌊(η / 16) / a⌋₊

def ratio (l η : ℝ) : ℕ := ⌈16 * l / η⌉₊

variable {a l η : ℝ} {i : PlaneSite} {z : Site}

@[simp] theorem origin_time (a l : ℝ) (i : PlaneSite) : origin a l i 0 = 0 := by
  simp [origin, translationSite, lift]

theorem origin_close (ha : 0 < a) (l : ℝ) (i : PlaneSite) :
    dist (latticePoint a (origin a l i)) (lift (center l i)) ≤ a := by
  rw [dist_eq_norm]
  exact norm_latticePoint_translationSite_sub_le ha _

theorem radius_bounds (ha : 0 < a) (hη : 0 < η) (hs : η < l / 10) :
    l / 2 - η / 2 - a ≤ a * radius a l η ∧ a * radius a l η ≤ l / 2 - η / 2 := by
  have h := (div_lt_iff₀' ha).mp (Nat.lt_floor_add_one ((l / 2 - η / 2) / a))
  refine ⟨?_, (le_div_iff₀' ha).mp (Nat.floor_le (div_nonneg (by linarith) ha.le))⟩
  unfold radius
  linarith

theorem gap_bounds (ha : 0 < a) (hη : 0 < η) (hm : a ≤ η / 64) :
    η / 32 ≤ a * gap a η ∧ a * gap a η ≤ η / 16 := by
  have h := (div_lt_iff₀' ha).mp (Nat.lt_floor_add_one ((η / 16) / a))
  refine ⟨?_, (le_div_iff₀' ha).mp (Nat.floor_le (div_nonneg (by positivity) ha.le))⟩
  unfold gap
  linarith

theorem radius_ratio (ha : 0 < a) (hη : 0 < η) (hs : η < l / 10) (hm : a ≤ η / 64) :
    radius a l η ≤ ratio l η * gap a η := by
  have hl : 0 < l := by linarith
  have he : (16 * l / η) * (η / 32) = l / 2 := by field_simp; norm_num
  have hh := mul_le_mul (Nat.le_ceil (16 * l / η)) (gap_bounds ha hη hm).1
    (by positivity) (by positivity)
  rw [he, mul_left_comm] at hh
  have ht := (radius_bounds ha hη hs).2.trans ((sub_le_self _ (half_pos hη).le).trans hh)
  exact_mod_cast (mul_le_mul_iff_right₀ ha).mp ht

/-- Geometric error from replacing the fixed center by a lattice site. -/
theorem radial_error (ha : 0 < a) (l : ℝ) (i : PlaneSite) (z : Site) :
    |dist (latticePoint a z) (lift (center l i)) -
      a * (latticeRadius (z - origin a l i) : ℝ)| ≤ a := by
  let c := lift (center l i)
  let y := latticePoint a (origin a l i)
  have he : dist c y ≤ a := (dist_comm c y).trans_le (origin_close ha l i)
  rw [← Observation.site_distance ha, dist_comm (latticePoint a z) c,
    dist_comm (latticePoint a z) y]
  exact (abs_dist_sub_le c y (latticePoint a z)).trans he

theorem inner_sites (ha : 0 < a) (hη : 0 < η) (hs : η < l / 10) (hm : a ≤ η / 64)
    (hx : dist (latticePoint a z) (lift (center l i)) ≤ l / 2 - η) :
    latticeRadius (z - origin a l i) + gap a η ≤ radius a l η := by
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [Nat.cast_add, mul_add]
  linarith only [hm, hη, hx, (abs_le.mp (radial_error ha l i z)).1, (gap_bounds ha hη hm).2,
    (radius_bounds ha hη hs).1]

theorem outer_sites (ha : 0 < a) (hη : 0 < η) (hs : η < l / 10) (hm : a ≤ η / 64)
    (hx : l / 2 ≤ dist (latticePoint a z) (lift (center l i))) :
    radius a l η + gap a η ≤ latticeRadius (z - origin a l i) := by
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [Nat.cast_add, mul_add]
  linarith only [hm, hη, hx, (abs_le.mp (radial_error ha l i z)).2, (gap_bounds ha hη hm).2,
    (radius_bounds ha hη hs).2]

/-- Every shell in a full lattice collar is admissible, so the report
can read a band of positive thickness on the physical scale. -/
theorem shell_sites (ha : 0 < a) (hη : 0 < η) (hs : η < l / 10) (hm : a ≤ η / 64)
    {t : ℕ} (hl : radius a l η ≤ t + gap a η) (hu : t ≤ radius a l η + gap a η)
    (hz : z ∈ Transfer.shell (origin a l i) t) : latticePoint a z ∈ shell l η i := by
  have ht := abs_le.mp (radial_error ha l i z)
  rw [Transfer.mem_shell.mp hz] at ht
  have ht₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl) ha.le
  have ht₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu) ha.le
  rw [Nat.cast_add, mul_add] at ht₁ ht₂
  obtain ⟨hr, hr'⟩ := radius_bounds ha hη hs
  have hg := (gap_bounds ha hη hm).2
  change l / 2 - 3 * η / 4 ≤ _ ∧ _ ≤ l / 2 - η / 4
  constructor <;> linarith

end UniqueCFT.Narrow.Germ
end
