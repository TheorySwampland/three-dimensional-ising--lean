module

public import NonGaussianQFT.Current.Expansion
import NonGaussianQFT.Deletion.DSS
import NonGaussianQFT.Current.Connectivity

/-! Restoring a single edge in a finite ferromagnetic graph. The change in
each covariance entry is an exact positive multiple of its first variation
at the original graph when the restored coupling is positive. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Covariance with exactly the interactions in A retained. Vertices without
interactions remain independent unit-variance spins. -/
def partialCorr (A : Finset E) (x y : V) : ℝ :=
  expectation A (edgeExponents g.left g.right) g.coupling (Pi.single x 1 + Pi.single y 1)

private def onEdges (A : Finset E) : Graph V E where
  left := g.left
  right := g.right
  coupling := fun e => if e ∈ A then g.coupling e else 0
  nonneg := fun e => by split <;> first | exact g.nonneg e | exact le_rfl

private theorem expectation_onEdges (A : Finset E) (p : V → ℕ) :
    expectation ((g.onEdges A).edges Finset.univ)
      (edgeExponents (g.onEdges A).left (g.onEdges A).right) (g.onEdges A).coupling p =
    expectation A (edgeExponents g.left g.right) g.coupling p := by
  have he : (g.onEdges A).edges Finset.univ = Finset.univ := by
    ext e
    simp
  have hb (σ : V → Bool) :
      boltzmann Finset.univ (edgeExponents (g.onEdges A).left (g.onEdges A).right)
        (g.onEdges A).coupling σ = boltzmann A (edgeExponents g.left g.right) g.coupling σ := by
    simp only [boltzmann, onEdges, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [he, expectation, numerator, hb]

private theorem corr_onEdges (A : Finset E) (x y : V) :
    (g.onEdges A).corr Finset.univ x y = g.partialCorr A x y := by
  rw [corr_eq_expectation, g.expectation_onEdges]
  rfl

theorem partialCorr_self (A : Finset E) (x : V) : g.partialCorr A x x = 1 := by
  rw [← g.corr_onEdges, corr, pair_self]
  exact div_self ((g.onEdges A).Z_pos Finset.univ).ne'

omit [Fintype E] [DecidableEq E] in
theorem partialCorr_comm (A : Finset E) (x y : V) :
    g.partialCorr A x y = g.partialCorr A y x := by
  unfold partialCorr
  rw [add_comm]

theorem partialCorr_edges (D : Finset V) : g.partialCorr (g.edges D) = g.corr D := by
  funext x y
  exact (g.corr_eq_expectation D x y).symm

omit [Fintype E] in
private theorem numerator_insert_left (term : E → V → ℕ) (k : E → ℝ)
    {A : Finset E} {e : E} (he : e ∉ A) (p : V → ℕ) :
    numerator (insert e A) term k p =
      Real.cosh (k e) * numerator A term k p +
      Real.sinh (k e) * numerator A term k (term e + p) := by
  unfold numerator
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [boltzmann, Finset.sum_insert he, Real.exp_add, exp_mul_monomial, monomial_add]
  ring

omit [Fintype E] in
private theorem expectation_insert_sub (term : E → V → ℕ) (k : E → ℝ)
    {A : Finset E} {e : E} (he : e ∉ A) (p : V → ℕ) :
    expectation (insert e A) term k p - expectation A term k p =
      (Real.sinh (k e) * numerator A term k 0 / numerator (insert e A) term k 0) *
      (expectation A term k (term e + p) - expectation A term k (term e) *
        expectation A term k p) := by
  have hA := partition_pos A term k
  have hAe := partition_pos (insert e A) term k
  unfold expectation
  field_simp
  rw [numerator_insert_left term k he p, numerator_insert_left term k he 0, add_zero]
  ring

/-- If the test is uncorrelated with an endpoint of an absent edge, restoring
the ferromagnetic coupling on that edge cannot increase its variance. -/
theorem variance_insert_le
    {A : Finset E} {e : E} (he : e ∉ A) (a : V → ℝ)
    (ha : (∑ x, a x * g.partialCorr A (g.left e) x) = 0 ∨
      (∑ x, a x * g.partialCorr A (g.right e) x) = 0) :
    (∑ x, ∑ y, a x * a y * g.partialCorr (insert e A) x y) ≤
      ∑ x, ∑ y, a x * a y * g.partialCorr A x y := by
  let term := edgeExponents g.left g.right
  let c := Real.sinh (g.coupling e) * numerator A term g.coupling 0 /
    numerator (insert e A) term g.coupling 0
  have hc : 0 ≤ c := div_nonneg
    (mul_nonneg (Real.sinh_nonneg_iff.mpr (g.nonneg e)) (partition_pos _ _ _).le)
    (partition_pos _ _ _).le
  have hs := (g.onEdges A).signedFourth Finset.univ (g.left e) (g.right e) a
  simp only [g.corr_onEdges, Z_pair_pair_div_eq_expectation, g.expectation_onEdges] at hs
  have hzero : 2 * (∑ x, a x * g.partialCorr A (g.left e) x) *
      (∑ x, a x * g.partialCorr A (g.right e) x) = 0 := by
    rcases ha with h | h <;> simp [h]
  rw [hzero] at hs
  apply sub_nonpos.mp
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos hc hs)
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_sub]
  unfold partialCorr
  rw [expectation_insert_sub _ _ he, mul_left_comm]
  rfl

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
