module

public import UniqueCFT.Observation.TilingWindow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Measurability, volume and null boundaries of local observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory

theorem tile_eq_pi (r : ℝ) (z : Index) :
    tile r z = Set.univ.pi (fun i => Set.Ico (z i * r) ((z i + 1 : ℝ) * r)) := by
  ext x
  simp [tile, Set.mem_pi]

theorem measurableSet_tile (r : ℝ) (z : Index) : MeasurableSet (tile r z) := by
  rw [tile_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_tile (r : ℝ) (z : Index) :
    volume (tile r z) = ENNReal.ofReal r ^ 3 := by
  rw [tile_eq_pi, volume_pi_pi]
  simp [Real.volume_Ico, add_mul]

theorem measurableSet_window (r : ℝ) (M : ℕ) (z : Index) :
    MeasurableSet (Window r M z) := by
  have he : Window r M z = ⋂ i, {x : Space | |x i - center r z i| ≤ M * r} := by
    ext x
    simp [Window]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (isClosed_le (((continuous_apply i).sub continuous_const).abs) continuous_const).measurableSet

/-- The countable family of grid hyperplanes is null for every fixed mesh. -/
theorem ae_offGrid (r : ℝ) : ∀ᵐ x : Space, OffGrid r x := by
  unfold OffGrid
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun n =>
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) i (n * r)

/-- The coordinate mirror preserves Lebesgue volume. -/
theorem measurePreserving_reflect (a : Fin 3) (r : ℝ) (z : Index) :
    MeasurePreserving (reflect a r z) := by
  let g : Fin 3 → ℝ → ℝ := fun i t => if i = a then 2 * center r z i - t else t
  apply volume_preserving_pi (f := g)
  intro i
  by_cases h : i = a
  · simpa only [g, ite_eq_left h] using
      (volume : Measure ℝ).measurePreserving_sub_left (2 * center r z i)
  · simp only [g, ite_eq_right h]
    exact MeasurePreserving.id _

end UniqueCFT.Observation.Tiling
end
