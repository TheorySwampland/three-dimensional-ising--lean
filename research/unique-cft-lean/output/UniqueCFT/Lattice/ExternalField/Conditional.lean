module

public import UniqueCFT.Analysis.OddsCost
public import UniqueCFT.Lattice.ExternalField.Cover
public import UniqueCFT.Lattice.ExternalField.Separator
import Mathlib.Tactic.Ring

/-!
# Conditional endpoint distributions

Normalize the two-block table by its actual row weight. Full cross-ratio
bounds control all row ratios. If two boundary values differ only on a
small patch, only the bound for that patch is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ) (S T : Finset V)

/-- Conditional probability of `v` on `T` given `u` on `S`. -/
def condBlock (u : ↥S → Bool) (v : ↥T → Bool) : ℝ :=
  blockWeight J g S T u v / pinnedPart J g S u

theorem condBlock_nonneg (u : ↥S → Bool) (v : ↥T → Bool) : 0 ≤ condBlock J g S T u v :=
  div_nonneg (blockWeight_nonneg J g S T u v) (pinnedPart_pos J g S u).le

theorem condBlock_pos (hST : Disjoint S T) (u : ↥S → Bool) (v : ↥T → Bool) :
    0 < condBlock J g S T u v :=
  div_pos (blockWeight_pos J g S T hST u v) (pinnedPart_pos J g S u)

theorem sum_blockWeight_row (u : ↥S → Bool) :
    (∑ v, blockWeight J g S T u v) = pinnedPart J g S u := by
  unfold blockWeight pinnedPart pinnedMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hs : (fun x : ↥S => σ x.val) = u <;> simp [patternEvent, hs]

theorem sum_condBlock (u : ↥S → Bool) : ∑ v, condBlock J g S T u v = 1 := by
  simp only [condBlock, div_eq_mul_inv, ← Finset.sum_mul, sum_blockWeight_row,
    mul_inv_cancel₀ (pinnedPart_pos J g S u).ne']

theorem condBlock_split (U : Finset V) (h : Separates J S U T)
    (u : ↥S → Bool) (v : ↥T → Bool) :
    condBlock J g S T u v = ∑ w, condBlock J g S U u w * condBlock J g U T w v := by
  unfold condBlock
  rw [blockWeight_split J g S U T h, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem condBlock_le_of_minor {C : ℝ} (u u' : ↥S → Bool) (v : ↥T → Bool)
    (h : ∀ v', blockWeight J g S T u v * blockWeight J g S T u' v' ≤
      C * (blockWeight J g S T u v' * blockWeight J g S T u' v)) :
    condBlock J g S T u v ≤ C * condBlock J g S T u' v := by
  rw [condBlock, condBlock, ← mul_div_assoc,
    div_le_div_iff₀ (pinnedPart_pos J g S u) (pinnedPart_pos J g S u'),
    ← sum_blockWeight_row J g S T u, ← sum_blockWeight_row J g S T u']
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v' _
  rw [mul_assoc, mul_comm (blockWeight J g S T u' v)]
  exact h v'

/-- Changing only a patch costs its own comparison constant. The spins on
the remainder of the conditioning block are fixed throughout the change. -/
theorem condBlock_le_of_patch (hST : Disjoint S T) (P : Finset V) (hP : P ⊆ S) {C : ℝ}
    (h : ∀ f, CrossRatioBound (blockWeight J f P T) C)
    (u u' : ↥S → Bool) (v : ↥T → Bool)
    (hu : ∀ x : ↥S, x.val ∉ P → u x = u' x) :
    condBlock J g S T u v ≤ C * condBlock J g S T u' v := by
  apply condBlock_le_of_minor
  intro v'
  have he := patch_odds_le J g S T P hST hP h u u' v v' hu
  rw [← mul_div_assoc, div_le_div_iff₀ (blockWeight_pos J g S T hST _ _)
    (blockWeight_pos J g S T hST _ _), mul_assoc, mul_comm (blockWeight J g S T u' v)] at he
  exact he

/-- Conditional and unconditional tables have identical extreme log odds. -/
theorem extremeLogOdds_eq_condBlock (hST : Disjoint S T) :
    extremeLogOdds (blockWeight J g S T) =
      Real.log (condBlock J g S T ⊥ ⊥) + Real.log (condBlock J g S T ⊤ ⊤) -
      Real.log (condBlock J g S T ⊥ ⊤) - Real.log (condBlock J g S T ⊤ ⊥) := by
  have h := blockWeight_pos J g S T hST
  rw [extremeLogOdds, Real.log_div (mul_pos (h _ _) (h _ _)).ne' (mul_pos (h _ _) (h _ _)).ne',
    Real.log_mul (h _ _).ne' (h _ _).ne', Real.log_mul (h _ _).ne' (h _ _).ne']
  simp only [condBlock, Real.log_div (h _ _).ne' (pinnedPart_pos J g S _).ne']
  ring

end UniqueCFT.Mixing
end
