module

public import NonGaussianQFT.Grid.Basic
public import NonzeroQFT.SelectionGibbs

/-! The lattice graph on a box agrees with the prescribed free Gibbs law,
including the zero extension of spins at sites outside the box. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter RandomCurrent
open scoped Topology

/-- Translate a graph spin monomial on a box to the free-box expectation.
Each edge of the graph corresponds to one positively oriented bond. -/
theorem graph_box_expectation (r : ℕ) (p : ↥(box r) → ℕ)
    (F : BoxConfig r → ℝ) (hF : ∀ σ, FiniteSpin.monomial p σ = F σ) :
    let g := graph (box r)
    FiniteSpin.expectation (g.edges Finset.univ)
      (FiniteSpin.edgeExponents g.left g.right) g.coupling p =
        boxExpectation r criticalBeta .free F := by
  let g := graph (box r)
  have hedge : g.edges Finset.univ = Finset.univ := by ext; simp
  have hterm (e : ↥(bonds (box r))) :
      FiniteSpin.edgeExponents g.left g.right e = bondExponents r e.val :=
    (bondExponents_eq_pair (r := r) e.property).symm
  have hb (σ : BoxConfig r) :
      FiniteSpin.boltzmann (g.edges Finset.univ) (FiniteSpin.edgeExponents g.left g.right)
        g.coupling σ =
      FiniteSpin.boltzmann (boxBonds r) (bondExponents r) (fun _ => criticalBeta) σ := by
    simp only [FiniteSpin.boltzmann, hedge, hterm]
    rw [← Finset.sum_coe_sort (boxBonds r)
      (fun e => criticalBeta * FiniteSpin.monomial (bondExponents r e) σ)]
    rfl
  dsimp only [g] at hb ⊢
  rw [← expectation_boxBonds_eq criticalBeta p F hF]
  simp only [FiniteSpin.expectation, FiniteSpin.numerator, hb]

/-- The graph correlation agrees with the Gibbs two-point function even at
coincident labels or sites outside the box. -/
theorem G_box (r : ℕ) (x y : Site) :
    G (box r) x y = boxExpectation r criticalBeta .free
      (fun σ => localSpin .free σ x * localSpin .free σ y) := by
  by_cases hx : x ∈ box r
  · by_cases hy : y ∈ box r
    · rw [G_of_mem hx hy, Graph.corr_eq_expectation]
      apply graph_box_expectation
      intro σ
      simp [FiniteSpin.monomial_add, monomial_single, localSpin, FiniteSpin.sign, hx, hy]
    · simp [G, hy, localSpin, boxExpectation]
  · simp [G, hx, localSpin, boxExpectation]

/-- Free boxes recover the stationary two-point function of every critical state. -/
theorem tendsto_G_box (ν : CriticalState) (x y : Site) :
    Tendsto (fun r => G (box r) x y) atTop (𝓝 (spinCorrelation ν (y - x))) := by
  simpa only [G_box, ν.correlate] using ν.property.tendsto_pair x y

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
