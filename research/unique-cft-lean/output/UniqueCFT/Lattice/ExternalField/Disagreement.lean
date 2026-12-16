module

public import UniqueCFT.Lattice.ExternalField.Conditional
public import UniqueCFT.Lattice.ExternalField.Patch
import Mathlib.Tactic.Linarith

/-!
# A single-separator bound by local disagreements

Fix two extreme patterns on the near block. Couple the resulting laws
of the intermediate spins in any way. The log odds across the full
region are controlled by the sum of the patch disagreement probabilities,
each multiplied by its own cross-ratio excess toward the far block.
No estimate on the probability of a particular endpoint pattern is used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical

variable {ι V : Type*} [Fintype V] {J : V → V → ℝ} {g : V → ℝ} {U T : Finset V}
    {I : Finset ι} {P : ι → Finset V} {d : ι → ℝ} {C : ℝ}

/-- For every reference boundary value `z`, the cost to change the
conditional probability is relative to the value at `z`. -/
theorem condBlock_sub_le_patchCost (hUT : Disjoint U T)
    (hP : ∀ i ∈ I, P i ⊆ U) (hcov : ∀ x ∈ U, ∃ i ∈ I, x ∈ P i)
    (hd : ∀ i ∈ I, 0 ≤ d i) (hC : CrossRatioBound (blockWeight J g U T) C)
    (h : ∀ i ∈ I, ∀ f, CrossRatioBound (blockWeight J f (P i) T) (1 + d i))
    (v : ↥T → Bool) (x y z : ↥U → Bool) :
    condBlock J g U T x v - condBlock J g U T y v ≤
      C * patchCost I P d x y * condBlock J g U T z v := by
  let F := fun a => condBlock J g U T a v
  have hstep (i : ι) (hi : i ∈ I) (a b : ↥U → Bool)
      (hab : ∀ j : ↥U, j.val ∉ P i → a j = b j) : F a - F b ≤ C * d i * F z := by
    have ha : F a ≤ (1 + d i) * F b :=
      condBlock_le_of_patch J g U T hUT _ (hP i hi) (h i hi) a b v hab
    have hb : F b ≤ C * F z := condBlock_le_of_minor J g U T b z v (hC b z v)
    linarith only [ha, mul_le_mul_of_nonneg_left hb (hd i hi)]
  refine (sub_le_patchCost I P (fun i => C * d i * F z) F hcov hstep x y).trans_eq ?_
  simp only [patchCost, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rfl
  · simp

/-- A deterministic one-surface estimate. The coupling need not be
monotone. Only the small patches require uniformity over background fields. -/
theorem extremeLogOdds_le_disagreement {S : Finset V} (hsep : Separates J S U T)
    (hST : Disjoint S T) (hUT : Disjoint U T)
    (hP : ∀ i ∈ I, P i ⊆ U) (hcov : ∀ x ∈ U, ∃ i ∈ I, x ∈ P i)
    (hd : ∀ i ∈ I, 0 ≤ d i) (hC : CrossRatioBound (blockWeight J g U T) C)
    (h : ∀ i ∈ I, ∀ f, CrossRatioBound (blockWeight J f (P i) T) (1 + d i))
    {π : (↥U → Bool) → (↥U → Bool) → ℝ}
    (hπ : TableCoupling (condBlock J g S U ⊥) (condBlock J g S U ⊤) π) :
    extremeLogOdds (blockWeight J g S T) ≤
      2 * C * ∑ i ∈ I, d i * patchDisagreement π (P i) := by
  have hpos (u : ↥S → Bool) (v : ↥T → Bool) :
      0 < ∑ w, condBlock J g S U u w * condBlock J g U T w v := by
    rw [← condBlock_split J g S T U hsep]
    exact condBlock_pos J g S T hST u v
  have he := condBlock_sub_le_patchCost hUT hP hcov hd hC h
  have hc := hπ.log_odds_le (sum_condBlock J g S U ⊥) (sum_condBlock J g S U ⊤)
    (F := fun x => condBlock J g U T x ⊥) (G := fun x => condBlock J g U T x ⊤)
    (d := fun x y => C * patchCost I P d x y)
    (hpos ⊥ ⊥) (hpos ⊤ ⊥) (hpos ⊥ ⊤) (hpos ⊤ ⊤)
    (he ⊥) (fun x y z => by rw [patchCost_symm I P d x y]; exact he ⊤ y x z)
  rw [patchCost_average, ← mul_assoc] at hc
  rw [extremeLogOdds_eq_condBlock J g S T hST]
  simpa only [condBlock_split J g S T U hsep] using hc

end UniqueCFT.Mixing
end
