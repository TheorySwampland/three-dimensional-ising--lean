module

public import UniqueCFT.Analysis.Odds
public import UniqueCFT.Lattice.Mixing.Block

/-! Marginal log-supermodularity in arbitrary real fields. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {V : Type*} [Fintype V]

private lemma restricted_nonneg (J : V → V → ℝ) (g : V → ℝ)
    (p : (V → Bool) → Prop) [DecidablePred p] :
    0 ≤ (fun σ : V → Bool => if p σ then DSS.mass J g σ else 0) := by
  intro σ
  change 0 ≤ if p σ then DSS.mass J g σ else 0
  split
  · exact (DSS.mass_pos J g σ).le
  · exact le_rfl

/-- Four functions applied before summation over all unobserved spins. -/
lemma blockWeight_lattice (J : V → V → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (g : V → ℝ) (S T : Finset V) (u u' : ↥S → Bool) (v v' : ↥T → Bool) :
    blockWeight J g S T u v * blockWeight J g S T u' v' ≤
    blockWeight J g S T (u ⊓ u') (v ⊓ v') *
      blockWeight J g S T (u ⊔ u') (v ⊔ v') := by
  unfold blockWeight
  apply four_functions_theorem_univ
  · exact restricted_nonneg J g _
  · exact restricted_nonneg J g _
  · exact restricted_nonneg J g _
  · exact restricted_nonneg J g _
  intro σ τ
  have h₀ : ∀ σ : V → Bool, ∀ p : Prop, ∀ [Decidable p],
      0 ≤ if p then DSS.mass J g σ else 0 := by
    intro ξ p hp
    split
    · exact (DSS.mass_pos J g ξ).le
    · exact le_rfl
  split
  · next hσ =>
    split
    · next hτ =>
      obtain ⟨rfl, rfl⟩ := hσ
      obtain ⟨rfl, rfl⟩ := hτ
      split
      · split
        · exact DSS.mass_lattice J hJ g σ τ
        · next h => exact (h ⟨rfl, rfl⟩).elim
      · next h => exact (h ⟨rfl, rfl⟩).elim
    · rw [mul_zero]
      exact mul_nonneg (h₀ _ _) (h₀ _ _)
  · rw [zero_mul]
    exact mul_nonneg (h₀ _ _) (h₀ _ _)

/-- Every ordered two-by-two minor has nonnegative determinant. -/
lemma blockWeight_orderedMinor (J : V → V → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (g : V → ℝ) (S T : Finset V) :
    OrderedMinor (blockWeight J g S T) := by
  intro u u' v v' hu hv
  simpa only [inf_eq_left.mpr hu, sup_eq_right.mpr hu, inf_eq_right.mpr hv,
    sup_eq_left.mpr hv] using blockWeight_lattice J hJ g S T u u' v' v

end UniqueCFT.Mixing

end
