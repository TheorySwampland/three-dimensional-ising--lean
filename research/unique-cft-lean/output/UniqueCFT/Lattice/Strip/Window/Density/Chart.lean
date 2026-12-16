module

public import UniqueCFT.Lattice.Strip.Window.Density.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! On the independent copies the two spectator corrections are exactly
the inverse roots of the single-site-block conditional likelihoods. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Transfer Likelihood

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p)

open PatternWeights

variable (ν : CriticalState) (x y : PlaneSite → Bool)

theorem left_correction :
    correctionRatio (leftTable (b.distribution ν) (readPattern b.first x))
      (b.leftLabel x) (readPattern p.first x) =
      (ratio (planeLaw ν) p.first b.first (b.volume \ b.left) x)⁻¹ := by
  rw [correctionRatio, spectatorMass, left_row, left_total, left_column, ← mass_union,
    ratio_whole ν x b.disjoint_first b.left_inside, Finset.union_comm b.first]
  change _ * _ / b.distribution ν (b.label x) (core p x) = _
  rw [distribution_read]
  change mass (planeLaw ν) (b.volume \ p.first) x / mass (planeLaw ν) b.first x * _ / _ = _
  field_simp [fun A => (mass_pos (positive_planeLaw ν) A x).ne']

theorem right_correction :
    correctionRatio (rightTable (b.distribution ν) (readPattern b.second x))
      (b.rightLabel x) (readPattern p.second x) =
      (ratio (planeLaw ν) p.second b.second (b.volume \ b.right) x)⁻¹ := by
  rw [correctionRatio, spectatorMass, right_row, right_total, right_column, ← mass_union,
    ratio_whole ν x b.disjoint_second b.right_inside, Finset.union_comm b.second]
  change _ * _ / b.distribution ν (b.label x) (core p x) = _
  rw [distribution_read]
  change mass (planeLaw ν) (b.volume \ p.second) x / mass (planeLaw ν) b.second x * _ / _ = _
  field_simp [fun A => (mass_pos (positive_planeLaw ν) A x).ne']

theorem chart_read :
    (b.chart ν).e.symm (readPattern b.volume x, readPattern b.volume y) =
      (((readPattern b.first x, readPattern b.second y), (b.leftLabel x, b.rightLabel y)),
        (readPattern p.first x, readPattern p.second y)) := rfl

theorem correction_sq :
    let w := (b.chart ν).e.symm (readPattern b.volume x, readPattern b.volume y)
    (b.model ν).correction w.1 w.2 ^ 2 =
      (ratio (planeLaw ν) p.first b.first (b.volume \ b.left) x)⁻¹ *
      (ratio (planeLaw ν) p.second b.second (b.volume \ b.right) y)⁻¹ := by
  rw [chart_read]
  exact (spinWeights_correction_sq (planeLaw ν) p.disjoint b.contain b.records
    (planeLaw_weight_pos ν) (readPattern b.first x, readPattern b.second y)
    (b.leftLabel x, b.rightLabel y) (readPattern p.first x, readPattern p.second y)).trans
    (congrArg₂ (· * ·) (b.left_correction ν x) (b.right_correction ν y))

theorem vacuum_nonneg (w : b.Boundary × b.Extra) (z : Pattern p.first × Pattern p.second) :
    0 ≤ (b.model ν).vacuum w z := by
  simp only [TwoCopy.vacuum, Fiber.vector, PiLp.toLp_apply, Fiber.productAmplitude, model,
    PatternWeights.model, PatternWeights.amplitude_eq, patternAmplitude]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem correction_on_copies :
    let w := (b.chart ν).e.symm (readPattern b.volume x, readPattern b.volume y)
    (b.model ν).correction w.1 w.2 =
      Real.sqrt ((ratio (planeLaw ν) p.first b.first (b.volume \ b.left) x)⁻¹) *
      Real.sqrt ((ratio (planeLaw ν) p.second b.second (b.volume \ b.right) y)⁻¹) := by
  have hp := (ratio_pos (positive_planeLaw ν) p.first b.first (b.volume \ b.left) x).le
  dsimp only
  rw [← Real.sqrt_mul (inv_nonneg.mpr hp), ← b.correction_sq ν x y, Real.sqrt_sq]
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)) (b.vacuum_nonneg ν _ _)

theorem density_nonneg (w : b.Boundary × b.Rest) (z : Pattern p.first × Pattern p.second) :
    0 ≤ (b.model ν).D w z :=
  div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Buffer


end UniqueCFT.StripWindow
end
