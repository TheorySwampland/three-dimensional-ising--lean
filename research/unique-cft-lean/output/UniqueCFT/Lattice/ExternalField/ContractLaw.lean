module

public import UniqueCFT.Lattice.ExternalField.ContractSum
public import UniqueCFT.Lattice.ExternalField.Conditional
public import UniqueCFT.Lattice.Erasure.Projected

/-!
# A block pin as a single terminal pin

The counting factor from isolated copies cancels in the normalized law.
Thus a single-terminal coupling can be used on a whole prescribed surface,
including in a domain in which that surface is empty.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent DSS
open IsingI.Harnack
open Erasure (pinMass pinPart pinnedLaw projectedLaw)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Graph V E) (g : V → ℝ) (S : Finset V) (b : Bool)

/-- Exact redundant-spin factor in the single-terminal partition sum. -/
theorem pinPart_contract :
    Erasure.pinPart (coupling (contractGraph G S)) (contractField S g) none b =
      (Fintype.card (↥S → Bool) : ℝ) * pinnedPart (coupling G) g S (fun _ => b) := by
  simp only [Erasure.pinPart, pinMass, mass_contract]
  rw [contract_sum S b (mass (coupling G) g)]
  apply congrArg ((Fintype.card (↥S → Bool) : ℝ) * ·)
  unfold pinnedPart
  apply Finset.sum_congr (by ext; simp)
  intro σ _
  by_cases hσ : (fun i : ↥S => σ i.val) = (fun _ => b) <;>
    simp [pinnedMass, patternEvent, hσ]

/-- The same redundant-spin factor for each observed pattern. -/
theorem projected_numerator_contract (U : Finset V) (u : ↥U → Bool) :
    (∑ τ : Option V → Bool, if (fun i : ↥U => τ (contractVertex S i.val)) = u
      then pinMass (coupling (contractGraph G S)) (contractField S g) none b τ else 0) =
      (Fintype.card (↥S → Bool) : ℝ) * blockWeight (coupling G) g S U (fun _ => b) u := by
  let F := fun σ : V → Bool => if (fun i : ↥U => σ i.val) = u then mass (coupling G) g σ else 0
  refine Eq.trans ?_ ((contract_sum S b F).trans ?_)
  · apply Finset.sum_congr rfl
    intro τ _
    by_cases hτ : τ none = b <;> simp [F, pinMass, hτ, mass_contract, Function.comp_def]
  · apply congrArg ((Fintype.card (↥S → Bool) : ℝ) * ·)
    unfold blockWeight
    apply Finset.sum_congr (by ext; simp)
    intro σ _
    by_cases hs : (fun i : ↥S => σ i.val) = (fun _ => b) <;>
      by_cases hu : (fun i : ↥U => σ i.val) = u <;> simp [F, hs, hu]

/-- Read any subset of the original spins through the contraction.
No disjointness between the observed and pinned sets is needed. -/
theorem projectedLaw_contract (U : Finset V) :
    projectedLaw (coupling (contractGraph G S)) (contractField S g) none b (contractVertex S) U =
      condBlock (coupling G) g S U (fun _ => b) := by
  funext u
  unfold projectedLaw pinnedLaw
  have hif (p : Prop) [Decidable p] (a c : ℝ) :
      (if p then a / c else 0) = (if p then a else 0) / c := by split <;> simp
  simp only [hif, ← Finset.sum_div]
  rw [projected_numerator_contract, pinPart_contract]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end UniqueCFT.Mixing
end
