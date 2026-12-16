module

public import IsingI.Harnack.Graph

/-!
# Wiring a block to a single terminal

Redirect both ends of every edge in the block to one new vertex. The
old vertices of the block remain isolated, with zero field. Keeping them
allows every ordinary site outside the block to be embedded by `some`.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent DSS
open IsingI.Harnack

variable {V E : Type} [DecidableEq V]

/-- Collapse the prescribed block onto `none`. -/
def contractVertex (S : Finset V) (x : V) : Option V :=
  if x ∈ S then none else some x

/-- Parallel and internal edges keep their original weights. Internal
edges become loops at the terminal. -/
def contractGraph (G : Graph V E) (S : Finset V) : Graph (Option V) E where
  left e := contractVertex S (G.left e)
  right e := contractVertex S (G.right e)
  coupling := G.coupling
  nonneg := G.nonneg

variable [Fintype V]

/-- Sum the original fields over the fibers of the contraction. -/
def contractField (S : Finset V) (g : V → ℝ) (x : Option V) : ℝ :=
  ∑ i, if x = contractVertex S i then g i else 0

theorem contractField_some (S : Finset V) (g : V → ℝ) (i : V) :
    contractField S g (some i) = if i ∈ S then 0 else g i := by
  rw [contractField, Finset.sum_eq_single i]
  · by_cases hi : i ∈ S <;> simp [contractVertex, hi]
  · intro j _ hj
    by_cases hj' : j ∈ S <;> simp [contractVertex, hj', Ne.symm hj]
  · simp

theorem contractField_none (S : Finset V) (g : V → ℝ) :
    contractField S g none = ∑ i ∈ S, g i := by
  have he (i : V) : (if none = contractVertex S i then g i else 0) =
      if i ∈ S then g i else 0 := by
    by_cases hi : i ∈ S <;> simp [contractVertex, hi]
  simp only [contractField, he, Finset.sum_ite_mem, Finset.univ_inter]

private theorem contract_source (S : Finset V) (g : V → ℝ) (τ : Option V → Bool) :
    (∑ x, contractField S g x * sgn (τ x)) =
      ∑ i, g i * sgn (τ (contractVertex S i)) := by
  simp only [contractField, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq']

variable [Fintype E]

private theorem edge_energy (G : Graph V E) (σ : V → Bool) :
    (∑ i, ∑ j, coupling G i j * sgn (σ i) * sgn (σ j)) =
      ∑ e, G.coupling e * sgn (σ (G.left e)) * sgn (σ (G.right e)) := by
  simp only [coupling, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := V)) (t := Finset.univ (α := E))]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq']

/-- A contracted spin assignment has exactly the mass of its pullback. -/
theorem mass_contract (G : Graph V E) (S : Finset V) (g : V → ℝ) (τ : Option V → Bool) :
    mass (coupling (contractGraph G S)) (contractField S g) τ =
      mass (coupling G) g (τ ∘ contractVertex S) := by
  simp only [mass, hamiltonian, edge_energy, contract_source, Function.comp_apply]
  rfl

end UniqueCFT.Mixing
end
