module

public import IsingI.Wall.Basic
public import IsingI.PositiveCurrent.Basic
public import NonGaussianQFT.Grid.Basic

/-! The positive orientation of the lattice array gives exactly the
couplings of the labelled random-current graph on the finite domain. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

/-- The labelled bond representation and the oriented array agree. -/
theorem J_eq (D : Finset Site) : J D = (Grid.graph D).fieldCoupling := by
  funext x y
  have ht : (Grid.graph D).edges Finset.univ = Finset.univ := by
    ext e
    simp [RandomCurrent.Graph.mem_edges]
  rw [RandomCurrent.Graph.fieldCoupling, ht]
  simp only [Subtype.ext_iff, Grid.left_val, Grid.right_val, Grid.coupling_eq]
  rw [← Finset.sum_subtype (Grid.bonds D) (p := fun e => e ∈ Grid.bonds D)
      (fun _ => Iff.rfl)
      (fun e => if y.val = boxBondTarget e then (if x.val = e.1 then criticalBeta else 0) else 0)]
  rw [Grid.bonds, Finset.sum_filter, Finset.sum_product, Finset.sum_eq_single x.val]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : y.val = x.val + Pi.single i 1
    · have hm : x.val + Pi.single i 1 ∈ D := h ▸ y.property
      simp [boxBondTarget, h, hm]
    · simp [boxBondTarget, h]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

open FiniteSpin in
private theorem mass_graph (D : Finset Site) (σ : ↥D → Bool) :
    DSS.mass (J D) 0 σ = boltzmann ((Grid.graph D).edges Finset.univ)
      (edgeExponents (Grid.graph D).left (Grid.graph D).right) (Grid.graph D).coupling σ := by
  rw [J_eq]
  simp only [DSS.mass, DSS.hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, RandomCurrent.Graph.fieldCoupling, Finset.sum_mul, boltzmann]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := ↥D))
    (t := (Grid.graph D).edges Finset.univ)]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq', edgeExponents, monomial_add,
    RandomCurrent.monomial_single, mul_assoc]
  rfl

/-- The zero-field covariance on a finite domain is the corresponding
two-point function of the induced lattice graph. -/
theorem correlation_eq (D : Finset Site) (x y : ↥D) :
    correlation (J D) 0 x y = Grid.G D x.val y.val := by
  rw [Grid.G_of_mem x.property y.property, RandomCurrent.Graph.corr_eq_expectation]
  simp only [DSS.correlation, DSS.average, DSS.part, mass_graph, FiniteSpin.expectation,
    FiniteSpin.numerator, FiniteSpin.monomial_zero, mul_one, FiniteSpin.monomial_add,
    RandomCurrent.monomial_single]
  congr! 3

end IsingI.Wall
end
