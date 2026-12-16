module

public import UniqueCFT.Lattice.Fusion.Ghost
public import NonGaussianQFT.Current.VisitDeletion
import Mathlib.Tactic.Ring

/-! Directed spin arrays for induced subgraphs. The full vertex set is
retained and every coupling across a deleted endpoint is dropped. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent FiniteSpin
open IsingI.Harnack

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Induce the edges on D, keeping the unused spins isolated. -/
def keptEdges (g : Graph V E) (D : Finset V) : Graph V ↥(g.edges D) where
  left e := g.left e
  right e := g.right e
  coupling e := g.coupling e
  nonneg e := g.nonneg e

def array (g : Graph V E) (D : Finset V) := coupling (keptEdges g D)

omit [Fintype V] [DecidableEq E] in
theorem array_nonneg (g : Graph V E) (D : Finset V) (i j : V) : 0 ≤ array g D i j :=
  coupling_nonneg _ _ _

omit [DecidableEq E] in
theorem array_energy (g : Graph V E) (D : Finset V) (σ : V → Bool) :
    (∑ u, ∑ v, array g D u v * DSS.sgn (σ u) * DSS.sgn (σ v)) =
      ∑ e ∈ g.edges D, g.coupling e * DSS.sgn (σ (g.left e)) * DSS.sgn (σ (g.right e)) := by
  have h := mass_coupling (keptEdges g D) σ
  rw [DSS.mass, boltzmann, Real.exp_eq_exp] at h
  simp only [DSS.hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, edgeExponents, monomial_add, RandomCurrent.monomial_single] at h
  refine h.trans ?_
  rw [← Finset.sum_coe_sort (g.edges D)]
  simp only [mul_assoc]
  rfl

omit [DecidableEq E] in
theorem array_mass (g : Graph V E) (D : Finset V) (σ : V → Bool) :
    DSS.mass (array g D) 0 σ =
      boltzmann (g.edges D) (edgeExponents g.left g.right) g.coupling σ := by
  simp only [DSS.mass, DSS.hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, array_energy, boltzmann, edgeExponents, monomial_add,
    RandomCurrent.monomial_single]
  simp only [mul_assoc]
  rfl

theorem array_corr (g : Graph V E) (D : Finset V) (i j : V) :
    DSS.correlation (array g D) 0 i j = g.corr D i j := by
  rw [g.corr_eq_expectation]
  simp only [DSS.correlation, DSS.average, DSS.part, array_mass, expectation, numerator,
    monomial_zero, mul_one, monomial_add, RandomCurrent.monomial_single]
  congr! 3

/-- The domain consisting of ordinary vertices only. -/
def ordinary (D : Finset V) : Finset (V ⊕ Bool) := D.disjSum ∅

omit [DecidableEq E] in
theorem ghost_edges (g : Graph V E) (h k : V → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (D : Finset V) (T : Finset Bool) :
    (ghost g h k hh hk).edges (D.disjSum T) = (g.edges D).disjSum (D ×ˢ T) := by
  ext (e|⟨i,b⟩) <;> simp [ghost]

end UniqueCFT.Fusion
end
