module

public import UniqueCFT.Selection.PotentialWing
public import UniqueCFT.Selection.PotentialJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Increase the two contact angles one at a time. Only the final
equal-angle reference enters the outer work bound. The intermediate
unequal-angle force cancels between the two steps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Real UniqueCFT.Geometry
open scoped Interval

/-- Signed force data on the active wing. The ray and the difference of
the isolated and actual readings can both have either sign. -/
structure WingRead where
  ray : ℝ
  isolated : ℝ → ℝ
  actual : ℝ → ℝ

def WingRead.gap (w : WingRead) (φ : ℝ) := w.isolated φ - w.actual φ

def WingRead.force (w : WingRead) (N s β : ℝ) : ℝ :=
  N * sin β * w.ray + N ^ 2 * s * ∫ φ in (0 : ℝ)..β, sin φ * w.gap φ

/-- Exact force split at an arbitrary intermediate angular cutoff. -/
theorem WingRead.split (w : WingRead) (N s : ℝ) {x β : ℝ} (hx : x ∈ Icc 0 β)
    (hi : IntervalIntegrable (fun φ => sin φ * w.gap φ) volume 0 β) :
    w.force N s β = N ^ 2 * s * (∫ φ in (0 : ℝ)..x, sin φ * w.gap φ) +
      outerForce N s β w.ray w.gap x := by
  rw [WingRead.force, outerForce, ← intervalIntegral.integral_add_adjacent_intervals
    (arc_subinterval hi le_rfl hx.1 hx.2) (arc_subinterval hi hx.1 hx.2 le_rfl)]
  ring

/-- Enlarge the active wing from β/2 to β. On the common inner arc,
the actual reading increases and the enlarged isolated reading lies
below the disk reading minus the straight deficit. On the outer pieces,
the old force is nonnegative and the new one is bounded by that of
the final equal-angle contact. -/
structure WingAdvance where
  final : ArcTail
  before : WingRead
  after : WingRead
  disk : ℝ
  straight : ℝ → ℝ
  before_sine : IntervalIntegrable (fun φ => sin φ * before.gap φ) volume 0 (final.β / 2)
  after_sine : IntervalIntegrable (fun φ => sin φ * after.gap φ) volume 0 final.β
  isolated : IntervalIntegrable
    (fun φ => sin φ * (disk - before.isolated φ - straight φ)) volume 0 (final.β / 4)
  shrinks : ∀ φ ∈ Ioo 0 (final.β / 4), before.actual φ ≤ after.actual φ
  includes : ∀ φ ∈ Ioo 0 (final.β / 4), after.isolated φ ≤ disk - straight φ
  old_ray : 0 ≤ before.ray
  old_gap : ∀ φ ∈ Icc (final.β / 4) (final.β / 2), 0 ≤ before.gap φ
  new_ray : after.ray ≤ final.ray
  new_gap : ∀ φ ∈ Icc (final.β / 4) final.β, after.gap φ ≤ final.gap φ

namespace WingAdvance

variable (w : WingAdvance)

def initialForce := w.before.force w.final.N w.final.s (w.final.β / 2)
def finalForce := w.after.force w.final.N w.final.s w.final.β

/-- Isolated-wedge cost weighted by the square of the lattice radius. -/
def wedge := (w.final.N * w.final.s) ^ 2 *
  ∫ φ in (0 : ℝ)..(w.final.β / 4), sin φ * (w.disk - w.before.isolated φ - w.straight φ)

/-- Total cost in the units used for the two-radius potential. -/
def cost := 8 * w.final.work / w.final.β + w.wedge

theorem near_le :
    (∫ φ in (0 : ℝ)..(w.final.β / 4), sin φ * w.after.gap φ) -
      (∫ φ in (0 : ℝ)..(w.final.β / 4), sin φ * w.before.gap φ) ≤
      ∫ φ in (0 : ℝ)..(w.final.β / 4), sin φ * (w.disk - w.before.isolated φ - w.straight φ) := by
  have hb := w.final.β_pos
  have hx : 0 ≤ w.final.β / 4 := by linarith only [hb]
  have hi := arc_subinterval w.after_sine le_rfl hx (by linarith only [hb])
  have hj := arc_subinterval w.before_sine le_rfl hx (by linarith only [hb])
  rw [← intervalIntegral.integral_sub hi hj]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hx (hi.sub hj) w.isolated
  intro φ hφ
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (sin_nonneg_of_nonneg_of_le_pi hφ.1.le
    (by linarith only [hφ.2, hb, w.final.β_lt]))
  unfold WingRead.gap
  linarith only [w.shrinks φ hφ, w.includes φ hφ]

theorem far_old :
    0 ≤ outerForce w.final.N w.final.s (w.final.β / 2) w.before.ray
      w.before.gap (w.final.β / 4) := by
  have hb := w.final.β_pos
  have hx : 0 ≤ w.final.β / 4 := by linarith only [hb]
  have hy : w.final.β / 4 ≤ w.final.β / 2 := by linarith only [hb]
  have hp : w.final.β / 2 ≤ π := by linarith only [hb, w.final.β_lt]
  refine add_nonneg (mul_nonneg (mul_nonneg w.final.N_pos.le
    (sin_nonneg_of_nonneg_of_le_pi (hx.trans hy) hp)) w.old_ray)
    (mul_nonneg (mul_nonneg (sq_nonneg _) w.final.s_pos.le) ?_)
  exact intervalIntegral.integral_nonneg hy fun φ hφ =>
    mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (hx.trans hφ.1) (hφ.2.trans hp)) (w.old_gap _ hφ)

theorem far_new :
    outerForce w.final.N w.final.s w.final.β w.after.ray w.after.gap (w.final.β / 4) ≤
      8 * w.final.work / (w.final.s * w.final.β) := by
  have hx : 0 ≤ w.final.β / 4 := by linarith only [w.final.β_pos]
  have hy : w.final.β / 4 ≤ w.final.β := by linarith only [w.final.β_pos]
  refine le_trans ?_ (outerForce.le_work w.final ⟨le_rfl, hy⟩)
  exact outerForce.mono w.final.N_pos.le w.final.s_pos.le hx hy w.final.β_lt.le w.new_ray
    (arc_subinterval w.after_sine hx hy le_rfl) (arc_subinterval w.final.sine hx hy le_rfl)
    w.new_gap

/-- One signed force increment is controlled by the equal-angle work
and the old isolated wedge discrepancy. -/
theorem force_bound : w.finalForce - w.initialForce ≤ w.cost / w.final.s := by
  have hb := w.final.β_pos
  have hs := w.final.s_pos
  have hx : 0 ≤ w.final.β / 4 := by linarith only [hb]
  rw [initialForce, finalForce,
    w.before.split _ _ ⟨hx, by linarith only [hb]⟩ w.before_sine,
    w.after.split _ _ ⟨hx, by linarith only [hb]⟩ w.after_sine]
  have he := mul_le_mul_of_nonneg_left w.near_le (mul_nonneg (sq_nonneg w.final.N) hs.le)
  have hcost : w.cost / w.final.s =
      8 * w.final.work / (w.final.s * w.final.β) +
      w.final.N ^ 2 * w.final.s * ∫ φ in (0 : ℝ)..(w.final.β / 4),
        sin φ * (w.disk - w.before.isolated φ - w.straight φ) := by
    unfold cost wedge
    field_simp
  rw [hcost]
  linarith only [w.far_new, w.far_old, he]

end WingAdvance

/-- Two enlargements with their common signed intermediate force. -/
theorem angleJump.le_wings {H : ℝ → ℝ} {β L base : ℝ} (hL : 0 ≤ L)
    (w w' : WingAdvance)
    (hbefore : H (β / 2) = base + π * L * w.initialForce)
    (hmid : w.finalForce = w'.initialForce)
    (hafter : H β = base + π * L * w'.finalForce) :
    angleJump H β ≤ π * L * (w.cost / w.final.s + w'.cost / w'.final.s) := by
  have he := add_le_add w.force_bound w'.force_bound
  rw [hmid] at he
  rw [angleJump, hafter, hbefore, add_sub_add_left_eq_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) (mul_nonneg pi_pos.le hL)

end UniqueCFT.Selection
end
