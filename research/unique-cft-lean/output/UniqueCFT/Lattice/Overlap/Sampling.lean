module

public import UniqueCFT.Lattice.Overlap.Geometry
public import UniqueCFT.Lattice.Even.Grid
import Mathlib.MeasureTheory.Function.Floor

/-! The all-even site convention at an arbitrary positive real
resolution. Coordinate shifts by two lattice steps commute with the map,
including at the half-open cell boundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

/-- Nearest even lattice point, choosing the upper site at a tie. -/
def evenSite (R : ℝ) (x : Point 2) : Site :=
  fun i => 2 * ⌊(R * x i + 1) / 2⌋

@[simp] theorem evenSite_nat (R : ℕ) : evenSite R = Observation.Tiling.sampleSite R := rfl

theorem evenSite_measurable (R : ℝ) : Measurable (evenSite R) :=
  Measurable.of_eval fun _ => by unfold evenSite; fun_prop

theorem evenSite_midpoint (R : ℝ) (x y : Point 2) :
    ∃ o : Site, evenSite R x + evenSite R y = 2 • o := by
  refine ⟨fun i => ⌊(R * x i + 1) / 2⌋ + ⌊(R * y i + 1) / 2⌋, ?_⟩
  funext i
  simp only [evenSite, Pi.add_apply, two_smul]
  ring

variable {R : ℝ}

/-- Error in physical coordinates is at most one lattice spacing. -/
theorem evenSite_close (hR : 0 < R) (x : Point 2) :
    ‖latticePoint R⁻¹ (evenSite R x) - x‖ ≤ R⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (inv_pos.mpr hR).le).mpr
  intro i
  change |R⁻¹ * (evenSite R x i : ℝ) - x i| ≤ R⁻¹
  apply (mul_le_mul_iff_right₀ hR).mp
  rw [← abs_of_pos hR, ← abs_mul, abs_of_pos hR, mul_sub, mul_inv_cancel_left₀ hR.ne',
    mul_inv_cancel₀ hR.ne']
  have hl := Int.floor_le ((R * x i + 1) / 2)
  have hu := Int.lt_floor_add_one ((R * x i + 1) / 2)
  unfold evenSite
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Real-mesh version of the even sampler used by the field readouts. -/
def evenSampler (hR : 0 < R) : Sampling.Grid R⁻¹ :=
  ⟨evenSite R, evenSite_measurable R, evenSite_close hR⟩

/-- Both bounds allow the two points to belong to a single cell. -/
theorem evenSite_distance (hR : 0 < R) (x y : Point 2) :
    R * dist x y - 2 ≤ (latticeRadius (evenSite R y - evenSite R x) : ℝ) ∧
    (latticeRadius (evenSite R y - evenSite R x) : ℝ) ≤ R * dist x y + 2 := by
  let X := latticePoint R⁻¹ (evenSite R x)
  let Y := latticePoint R⁻¹ (evenSite R y)
  have hx : dist X x ≤ R⁻¹ := (dist_eq_norm X x).trans_le (evenSite_close hR x)
  have hy : dist Y y ≤ R⁻¹ := (dist_eq_norm Y y).trans_le (evenSite_close hR y)
  have hxy : dist X Y = (latticeRadius (evenSite R y - evenSite R x) : ℝ) / R := by
    rw [dist_comm, dist_eq_norm]
    exact physical_lattice_distance hR _ _
  have hl : dist x y ≤ R⁻¹ + (dist X Y + R⁻¹) := by
    apply (dist_triangle_left x y X).trans
    exact add_le_add hx ((dist_triangle X Y y).trans (add_le_add le_rfl hy))
  have hu : dist X Y ≤ R⁻¹ + (dist x y + R⁻¹) := by
    apply (dist_triangle X x Y).trans
    exact add_le_add hx ((dist_triangle_right x Y y).trans (add_le_add le_rfl hy))
  rw [hxy] at hl hu
  have hl' := mul_le_mul_of_nonneg_left hl hR.le
  have hu' := mul_le_mul_of_nonneg_left hu hR.le
  simp only [mul_add, mul_inv_cancel₀ hR.ne', mul_div_cancel₀ _ hR.ne'] at hl' hu'
  constructor <;> linarith

/-- A translation by any even lattice vector is represented exactly. -/
theorem evenSite_add (hR : 0 < R) (x : Point 2) (z : Site) :
    evenSite R (x + (2 / R) • latticePoint 1 z) = evenSite R x + 2 • z := by
  funext j
  have he : (R * (x j + 2 / R * (z j : ℝ)) + 1) / 2 =
      (R * x j + 1) / 2 + z j := by field_simp; ring
  simp only [evenSite, latticePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
    he, Int.floor_add_intCast, two_smul]
  ring

theorem evenSite_shift (hR : 0 < R) (x : Point 2) (i : Fin 3) :
    evenSite R (x + (2 / R) • Pi.single i 1) = evenSite R x + 2 • (Pi.single i 1 : Site) := by
  have he : latticePoint 1 (Pi.single i 1) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [latticePoint, hj]
  simpa only [he] using evenSite_add hR x (Pi.single i 1)

theorem evenSite_sub (hR : 0 < R) (x : Point 2) (i : Fin 3) :
    evenSite R (x - (2 / R) • Pi.single i 1) = evenSite R x - 2 • (Pi.single i 1 : Site) := by
  apply eq_sub_iff_add_eq.mpr
  rw [← evenSite_shift hR, sub_add_cancel]

end UniqueCFT.Overlap
end
