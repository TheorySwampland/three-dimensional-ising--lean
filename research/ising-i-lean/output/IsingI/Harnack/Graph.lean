module

public import IsingI.Harnack.Basic
public import NonGaussianQFT.Deletion.DSSVariation

/-! Directed-coupling representation of zero-field current graphs. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : RandomCurrent.Graph V E)

/-- Collect parallel edges with the orientation used in the graph.
The DSS Hamiltonian counts an ordered pair once. -/
def coupling (u v : V) : ℝ :=
  ∑ e, if v = g.right e then (if u = g.left e then g.coupling e else 0) else 0

omit [Fintype V] in
theorem coupling_nonneg (u v : V) : 0 ≤ coupling g u v := by
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs <;> first | exact g.nonneg e | exact le_rfl

omit [Fintype V] in
theorem coupling_zero {u v : V} (h : ∀ e, g.left e = u → g.right e ≠ v) :
    coupling g u v = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases hu : u = g.left e
  · simp [Ne.symm (h e hu.symm)]
  · simp [hu]

theorem mass_coupling (σ : V → Bool) :
    DSS.mass (coupling g) 0 σ =
      boltzmann Finset.univ (edgeExponents g.left g.right) g.coupling σ := by
  simp only [DSS.mass, DSS.hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, coupling, Finset.sum_mul, boltzmann]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := V)) (t := Finset.univ (α := E))]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq', edgeExponents, monomial_add,
    RandomCurrent.monomial_single, mul_assoc]
  rfl

variable [DecidableEq E]

theorem correlation_eq (u v : V) :
    DSS.correlation (coupling g) 0 u v = g.corr Finset.univ u v := by
  have he : g.edges Finset.univ = Finset.univ := by ext; simp
  rw [g.corr_eq_expectation, he]
  simp only [DSS.correlation, DSS.average, DSS.part, mass_coupling, expectation, numerator,
    monomial_zero, mul_one, monomial_add, RandomCurrent.monomial_single]
  congr! 3

theorem grid_correlation (T : Finset Site) (x y : ↥T) :
    DSS.correlation (coupling (Grid.graph T)) 0 x y = Grid.G T x.val y.val := by
  rw [correlation_eq, Grid.G_of_mem x.property y.property]

end IsingI.Harnack
end
