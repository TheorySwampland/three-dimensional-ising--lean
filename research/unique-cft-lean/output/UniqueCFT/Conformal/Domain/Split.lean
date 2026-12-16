module

public import UniqueCFT.Conformal.Domain.Resolution

/-! The two spectral tails have opposite localization inputs. A real
linear cutoff suffices for the graph bound. Complex linearity of its
two summands is used to continue the translated vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {M : ModularAction E}

/-- The positive and negative tails of a modular cutoff. -/
structure Split (P : Resolution M) where
  plus : ℕ → E →L[ℂ] E
  minus : ℕ → E →L[ℂ] E
  high_eq : ∀ n x, P.high n x = plus n x + minus n x
  plus_bound : ∀ n x, ‖plus n x‖ ≤ ‖x‖
  minus_bound : ∀ n x, ‖minus n x‖ ≤ ‖x‖

end UniqueCFT.Diamond.Domain
end
