module

public import UniqueCFT.Lattice.Report.Null.Gram
public import UniqueCFT.Lattice.Report.Profile.PairUnit
public import UniqueCFT.Lattice.Report.Profile.PairScheme
public import UniqueCFT.Analysis.Rigidity.Ward.ChannelFlux

/-! Nondegeneracy of the two-point coefficient at unit separation.
The real Gram matrix is the identity in an orthonormal basis and the
entire coefficient matrix is invertible by finite nilpotence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Null Rigidity.Ward
open scoped TensorProduct RealInnerProductSpace

variable {Y V A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {b : Base A} {n : ℕ} {ℓ : Arc.Local A Y →ₗ[A] A}

local notation "E" => A ⊗[ℝ] V

theorem PairLimit.separate {J : E →ₗ[A] Arc.Local A Y} {C : E ≃ₗ[A] E}
    {H : E →ₗ[A] E →ₗ[A] A} {K : Kernel (Fin 2) E A}
    (h : PairLimit ℓ J C n unitPoint H)
    (hr : ∀ x y, b.residue (H x y) =
      ⟪coefficient b.residue.toLinearMap x,coefficient b.residue.toLinearMap y⟫)
    (hk : ManyLimit ℓ J C n (pairAt unitPoint) (K (pairAt unitPoint))) (x y : E)
    (he : ∀ u, K (pairAt unitPoint) ![x,u] = K (pairAt unitPoint) ![y,u]) : x = y :=
  gram_separate b H hr x y fun u =>
    (h.at_unit hk x u).trans ((he u).trans (h.at_unit hk y u).symm)

end UniqueCFT.Report.Profile
end
