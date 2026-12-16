module

public import UniqueCFT.Lattice.ExternalField.Pinning
public import UniqueCFT.Lattice.Wiring.Pair
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# From wired spin correlation to two-block odds

The zero-field reference ratio can be estimated before taking the
pinning limit. A uniform bound away from one for the two sign
correlations suffices. No lower bound on a partition sum is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V]

/-- The ratio of equal-sign to opposite-sign weights is controlled by
the correlation of the free terminal signs. -/
theorem part_ratio_le_wire (J : V → V → ℝ) (h k : V → ℝ) {d : ℝ}
    (hd : d < 1) (hw : Wiring.wirePair J h k ≤ d) :
    part J (h + k) / part J (h - k) ≤ (1 + d) / (1 - d) := by
  rw [Wiring.wirePair, div_le_iff₀ (add_pos (part_pos _ _) (part_pos _ _))] at hw
  rw [div_le_div_iff₀ (part_pos _ _) (sub_pos.mpr hd)]
  linarith only [hw]

/-- Before pinning, the four-entry zero-field ratio is the square of
the ratio for a single terminal sign. -/
theorem part_extreme_le_wire (J : V → V → ℝ) (h k : V → ℝ) {d : ℝ}
    (hd : d < 1) (hw : Wiring.wirePair J h k ≤ d) :
    part J (0 + h + k) * part J (0 - h - k) /
      (part J (0 + h - k) * part J (0 - h + k)) ≤ ((1 + d) / (1 - d)) ^ 2 := by
  rw [zero_add, zero_sub, show -h - k = -(h + k) by abel, part_neg,
    show -h + k = -(h - k) by abel, part_neg, ← sq, ← sq, ← div_pow]
  exact pow_le_pow_left₀ (div_pos (part_pos _ _) (part_pos _ _)).le
    (part_ratio_le_wire J h k hd hw) _

/-- Any uniform bound on the positive-strength terminal correlations
bounds the extreme cross ratio of the zero-field table. -/
theorem blockWeight_extreme_le_wire (J : V → V → ℝ) (S T : Finset V)
    (hST : Disjoint S T) {d : ℝ} (hd : d < 1)
    (hw : ∀ t : ℝ, 0 < t → Wiring.wirePair J (pinField S t) (pinField T t) ≤ d) :
    blockWeight J 0 S T (fun _ => true) (fun _ => true) *
    blockWeight J 0 S T (fun _ => false) (fun _ => false) /
    (blockWeight J 0 S T (fun _ => true) (fun _ => false) *
     blockWeight J 0 S T (fun _ => false) (fun _ => true)) ≤ ((1 + d) / (1 - d)) ^ 2 := by
  apply le_of_tendsto (tendsto_part_extreme J 0 S T hST)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact part_extreme_le_wire J _ _ hd (hw t ht)

end UniqueCFT.Mixing
end
