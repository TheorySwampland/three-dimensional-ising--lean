module

public import NonGaussianQFT.Deletion.DSSBasic
public import NonGaussianQFT.Deletion.DSSVariation
import NonGaussianQFT.Current.Expansion

/-! The signed fourth-cumulant bound for a finite labelled current graph,
including repeated labels, isolated vertices, parallel edges and loops. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : Graph V E)

/-- Collect the couplings in each ordered endpoint class. Each edge label
contributes once, regardless of the orientation used to present it. -/
private def couplingArray (D : Finset V) (u v : V) : ℝ :=
  ∑ e ∈ g.edges D, if v = g.right e then (if u = g.left e then g.coupling e else 0) else 0

omit [Fintype V] in
private theorem couplingArray_nonneg (D : Finset V) (u v : V) :
    0 ≤ g.couplingArray D u v := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> first | exact g.nonneg e | exact le_rfl

private theorem mass_couplingArray (D : Finset V) (σ : V → Bool) :
    DSS.mass (g.couplingArray D) 0 σ =
      boltzmann (g.edges D) (edgeExponents g.left g.right) g.coupling σ := by
  simp only [DSS.mass, DSS.hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, couplingArray, Finset.sum_mul, boltzmann]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := V)) (t := g.edges D)]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq', edgeExponents, monomial_add,
    monomial_single, mul_assoc]
  rfl


private theorem expectation_eq_average (D : Finset V) (p : V → ℕ) :
    expectation (g.edges D) (edgeExponents g.left g.right) g.coupling p =
      DSS.average (g.couplingArray D) 0 (fun σ => monomial p σ) := by
  simp only [DSS.average, DSS.part, g.mass_couplingArray, expectation, numerator,
    monomial_zero, mul_one]
  -- The two sums use different decidable equality instances on the vertices.
  congr! 3

variable [DecidableEq E]

/-- Ding–Song–Sun's arbitrary-field bound implies the required signed
fourth-moment inequality on every induced graph. -/
theorem signedFourth (g : Graph V E) : g.SignedFourth := by
  intro D i j a
  simp only [g.Z_pair_pair_div_eq_expectation, g.corr_eq_expectation, g.expectation_eq_average,
    monomial_add, monomial_single]
  exact DSS.signed_fourth (g.couplingArray D) (g.couplingArray_nonneg D) i j a

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
