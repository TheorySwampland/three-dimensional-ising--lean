module

public import UniqueCFT.Entropy.Pulse.Short.Series
public import UniqueCFT.Geometry.Pulse.Short.Gauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite list of active widths is bounded by the full scaled
series and the truncated endpoint sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}

open Geometry.Pulse.Short (fraction fraction_pos)

def total (R : ℝ) (G : ℝ → ℝ) (n : ℕ) :=
  ∑' j : ℕ, G ((2*R)/2^n*2^j)/2^j

namespace Budget

variable [TopologicalSpace.SeparableSpace H] {r : RailSchedule N Ω R}
    {v : Vacuum Ω} {G : ℝ → ℝ} (b : Budget r v G)

include b

theorem sum_cost (hR : 0 < R) (n N : ℕ) {L U C : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ U)
    (hc : 0 ≤ C) :
    (∑ j ∈ Finset.range N, if (2*R)*2^n*2^j ≤ L then G ((2*R)/2^n*2^j)/((2*R)/2^n*2^j) *
        (4*U+C*((2*R)*2^n*2^j)) else 0) ≤
      total R G n / ((2*R)/2^n) * (4*U) + (C / fraction n) * tail R G n L := by
  let x (j : ℕ) := G ((2*R)/2^n*2^j)/2^j
  let y (j : ℕ) := if (2*R)*2^n*2^j ≤ L then G ((2*R)/2^n*2^j) else 0
  have hx : (∑ j ∈ Finset.range N, x j) ≤ total R G n :=
    (b.sum n).sum_le_tsum _ (fun j _ => div_nonneg (b.nonneg _) (by positivity))
  have hy : (∑ j ∈ Finset.range N, y j) ≤ tail R G n L :=
    (b.tail_summable hR n hl).sum_le_tsum _ (fun _ _ => ite_nonneg (b.nonneg _) le_rfl)
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hy (div_nonneg hc (fraction_pos n).le)))
  rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hg := b.nonneg ((2*R)/2^n*2^j)
  unfold x y
  split
  · exact le_of_eq (by unfold fraction; field_simp)
  · rw [mul_zero, add_zero]
    positivity

omit b in
theorem total_error (_b : Budget r v G) (hR : 0 < R) (n : ℕ) (L : ℝ) :
    total R G n / ((2*R)/2^n) * (4*(4*fraction n*L)) = error R G n * L := by
  unfold total fraction error
  field_simp
  ring

end Budget

end UniqueCFT.Entropy.Pulse.Short
end
