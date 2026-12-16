module

public import UniqueCFT.Lattice.Narrow.Power
public import UniqueCFT.Lattice.Narrow.Curve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from physical separation to integer radii. Rounding the
near radius down and the far radius up preserves both inequalities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Power

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing IsingI

variable (p : Power) {a s D : ℝ} {Λ : Finset Site} {S T : Finset ↥Λ}

/-- Arbitrary finite patches in physical units, with a coefficient
that is uniform in the mesh and in the external field. -/
theorem physical (ha : 0 < a) (has : a ≤ s) (hD : 0 < D)
    (hsmall : 3 * (p.b : ℝ) * s ≤ D)
    (hs : ∀ i ∈ S, ∀ j ∈ S, a * (latticeRadius (j.val - i.val) : ℝ) ≤ 3 * s)
    (ht : ∀ i ∈ S, ∀ j ∈ T, D ≤ a * (latticeRadius (j.val - i.val) : ℝ))
    (g : ↥Λ → ℝ) :
    CrossRatioBound (blockWeight (Harnack.coupling (graph Λ)) g S T)
      (1 + p.C * (3 * s / D) ^ p.α) := by
  let r := ⌊3 * s / a⌋₊
  let R := ⌈D / a⌉₊
  have hs' := ha.trans_le has
  have hr : 0 < r := Nat.floor_pos.mpr ((le_div_iff₀ ha).mpr (by linarith))
  have hr' : (r : ℝ) ≤ 3 * s / a := Nat.floor_le (by positivity)
  have hR' : D / a ≤ (R : ℝ) := Nat.le_ceil _
  have hb : p.b * r ≤ R := by
    have he : (p.b : ℝ) * r ≤ R := calc
      _ ≤ p.b * (3 * s / a) := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
      _ = 3 * p.b * s / a := by ring
      _ ≤ D / a := div_le_div_of_nonneg_right hsmall ha.le
      _ ≤ _ := hR'
    exact_mod_cast he
  have hp (i) (hi : i ∈ S) (j) (hj : j ∈ S) : latticeRadius (j.val - i.val) ≤ r :=
    Nat.le_floor ((le_div_iff₀' ha).mpr (hs i hi j hj))
  have hq (i) (hi : i ∈ S) (j) (hj : j ∈ T) : R ≤ latticeRadius (j.val - i.val) :=
    Nat.ceil_le.mpr ((div_le_iff₀' ha).mpr (ht i hi j hj))
  have hratio : (r : ℝ) / R ≤ 3 * s / D := calc
    _ ≤ (3 * s / a) / (D / a) := div_le_div₀ (by positivity) hr' (div_pos hD ha) hR'
    _ = _ := div_div_div_cancel_right₀ ha.ne' _ _
  exact (p.patch hr hb hp hq g).mono (blockWeight_nonneg _ _ _ _)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hratio p.positive.le) p.hC.le))

end UniqueCFT.Narrow.Power
end
