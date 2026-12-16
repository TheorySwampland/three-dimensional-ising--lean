module

public import UniqueCFT.Entropy.WordDiagonalize
public import UniqueCFT.Entropy.Kosaki.Envelope

/-! A relative entropy test for two linear forms on a concrete algebra.
A normalized matrix average replaces the finite marginal by its trace
state while leaving the commuting partner unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : VonNeumannAlgebra H} {n : ℕ}

abbrev Form (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (H →L[ℂ] H) →ₗ[ℂ] ℂ

/-- Average an observable over the first matrix factor. -/
def Chart.erase (e : Chart F n) (X : H →L[ℂ] H) : H →L[ℂ] H :=
  (n : ℂ)⁻¹ • ∑ i, ∑ j, e.unit i j * X * e.unit j i

/-- The dual operation on a state. -/
def Chart.average (e : Chart F n) (ρ : Form H) : Form H where
  toFun X := ρ (e.erase X)
  map_add' X Y := by
    simp only [Chart.erase, mul_add, add_mul, Finset.sum_add_distrib, smul_add, map_add]
  map_smul' a X := by
    simp only [Chart.erase, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
    rw [smul_comm, map_smul]
    rfl

theorem Chart.average_apply (e : Chart F n) (ρ : Form H) (X : H →L[ℂ] H) :
    e.average ρ X = (n : ℂ)⁻¹ * ∑ i, ∑ j, ρ (e.unit i j * X * e.unit j i) := by
  change ρ (e.erase X) = _
  simp only [Chart.erase, map_smul, map_sum, smul_eq_mul]

namespace FiniteChain

/-- The variational resolvent in left-reference convention. -/
def score (N : VonNeumannAlgebra H) (ρ σ : Form H) (t : ℝ) : ℝ :=
  ⨆ X : ↥N, 2 * (ρ X.val).re -
    (t * (ρ (star X.val * X.val)).re + (σ (X.val * star X.val)).re)

/-- The entropy of two normalized forms on the algebra. -/
def relative (N : VonNeumannAlgebra H) (ρ σ : Form H) : ℝ :=
  Kosaki.entropyIntegral (score N ρ σ)

end FiniteChain
end UniqueCFT.Entropy.PulseWord.Algebra
end
