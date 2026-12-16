module

public import UniqueCFT.Entropy.Purification.Score
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The two weighted graphs of the row variational problems. Their
first coordinates lie in the original Hilbert space, while the adjoint
coordinates lie in its finite amplification. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Purification

open Amplification

abbrev Pair (ι H : Type*) := WithLp 2 (H × Space ι H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι]

def pair (x : H) (z : Space ι H) : Pair ι H := WithLp.toLp 2 (x,z)

theorem inner_pair (x y : H) (z w : Space ι H) :
    inner ℂ (pair x z) (pair y w) = inner ℂ x y + inner ℂ z w := rfl

variable [CompleteSpace H]

/-- Joint vector and the weighted adjoint coordinates of a direct test. -/
def direct (ξ : H) (η : Space ι H) (t p : ℝ) (X : H →L[ℂ] H) : Pair ι H :=
  pair (t • X ξ) (Real.sqrt (t * p) • diag ι (star X) η)

/-- Joint vector and the oppositely signed adjoint coordinates of a dual test. -/
def dual (ξ : H) (η : Space ι H) (t p : ℝ) (B : Space ι H →L[ℂ] H) : Pair ι H :=
  pair (t • B η) (-(Real.sqrt (t * p) • B.adjoint ξ))

end UniqueCFT.Entropy.PulseWord.Algebra.Purification
end
