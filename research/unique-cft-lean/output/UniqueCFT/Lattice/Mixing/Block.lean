module

public import NonGaussianQFT.Deletion.DSSGibbsMeasure

/-!
# Two-block marginals in a finite Ising model

The spin variables on either block carry the product order. Marginalizing the
remaining sites preserves the lattice inequality in every real external field.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {V : Type*} [Fintype V]

/-- The unnormalized joint distribution of the restrictions to two blocks. -/
def blockWeight (J : V → V → ℝ) (g : V → ℝ) (S T : Finset V)
    (u : ↥S → Bool) (v : ↥T → Bool) : ℝ :=
  ∑ σ : V → Bool, if (fun x : ↥S => σ x.val) = u ∧ (fun y : ↥T => σ y.val) = v
    then DSS.mass J g σ else 0

lemma blockWeight_nonneg (J : V → V → ℝ) (g : V → ℝ) (S T : Finset V)
    (u : ↥S → Bool) (v : ↥T → Bool) : 0 ≤ blockWeight J g S T u v := by
  apply Finset.sum_nonneg
  intro σ _
  split
  · exact (DSS.mass_pos J g σ).le
  · exact le_rfl

lemma blockWeight_pos (J : V → V → ℝ) (g : V → ℝ) (S T : Finset V)
    (hST : Disjoint S T) (u : ↥S → Bool) (v : ↥T → Bool) :
    0 < blockWeight J g S T u v := by
  let σ : V → Bool := fun i =>
    if hi : i ∈ S then u ⟨i, hi⟩ else if hj : i ∈ T then v ⟨i, hj⟩ else false
  have hS : (fun x : ↥S => σ x.val) = u := by
    funext x
    simp [σ, x.property]
  have hT : (fun y : ↥T => σ y.val) = v := by
    funext y
    have hy : y.val ∉ S := fun hs => Finset.disjoint_left.mp hST hs y.property
    simp [σ, hy, y.property]
  unfold blockWeight
  apply Finset.sum_pos'
  · intro τ _
    split
    · exact (DSS.mass_pos J g τ).le
    · exact le_rfl
  · exact ⟨σ, Finset.mem_univ _, by simp [hS, hT, DSS.mass_pos]⟩

end UniqueCFT.Mixing

end
