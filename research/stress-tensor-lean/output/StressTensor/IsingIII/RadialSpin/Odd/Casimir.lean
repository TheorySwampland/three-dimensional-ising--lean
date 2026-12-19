module

public import StressTensor.Unitarity.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The quadratic polynomial (L + 1)(L − s) isolates the negative
eigenvalue −(s + 1) on the Casimir level s(s + 1). Its trace in the
vector index detects that level for every spin at least one. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open StressTensor.Unitarity StressTensor.Unitarity.Angular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {d s : ℝ}

private def quadratic (s : ℝ) (v : Row E) : Row E :=
  A.L (A.L v) + (1 - s) • A.L v - s • v

private theorem negative_branch (v : Row E) (hm : A.M v = (s * (s + 1)) • v) :
    A.L (quadratic A s v) = (-(s + 1)) • quadratic A s v := by
  have h := A.cubic v
  rw [hm, map_smul] at h
  rw [quadratic, map_sub, map_add, map_smul, map_smul, eq_sub_of_add_eq (eq_sub_of_add_eq h)]
  module

private theorem trace_quadratic (u : E) :
    trace (quadratic A s) u = (2 : ℝ) • A.C u - (3 * s) • u := by
  simp [trace, quadratic, L_apply, e₀, e₁, e₂, C]
  module

/-- Positivity of the first descendant Gram form bounds the energy
from below on any nonzero Casimir eigenvector of spin at least one. -/
theorem energy_of_casimir (hp : A.Positive d) {s : ℝ} (hs : 1 ≤ s) {u : E} (hu : u ≠ 0)
    (hc : A.C u = (s * (s + 1)) • u) : s + 1 ≤ d := by
  by_contra! hd
  have hz (v : Row E) (hm : A.M v = (s * (s + 1)) • v) : quadratic A s v = 0 := by
    have h := hp (quadratic A s v)
    rw [negative_branch A v hm, pair_smul_right, ← add_mul] at h
    exact pair_zero _ (nonpos_of_mul_nonneg_right h (by linarith only [hd]))
  have ht : trace (quadratic A s) u = 0 := by
    rw [trace, hz (e₀ u) (by simp [M, e₀, hc]), hz (e₁ u) (by simp [M, e₁, hc]),
      hz (e₂ u) (by simp [M, e₂, hc])]
    simp
  rw [trace_quadratic, hc, smul_smul, ← sub_smul] at ht
  have hpos : 0 < 2 * (s * (s + 1)) - 3 * s := by nlinarith only [hs]
  exact smul_ne_zero hpos.ne' hu ht

end StressTensor.IsingIII.RadialSpin.Odd
end
