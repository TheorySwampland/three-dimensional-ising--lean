module

public import NonGaussianQFT.Fold.Basic
import NonGaussianQFT.Current.Expansion

/-! Boltzmann action and Fourier coefficients of a finite spin system. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Spin character of a parity source. -/
def spinCharacter (p : Source V) (σ : V → Bool) : ℝ :=
  FiniteSpin.monomial (fun x => (p x).val) σ

namespace Graph

variable (g : Graph V E)

/-- The exponent of the Gibbs weight on the induced graph. -/
def action (D : Finset V) (σ : V → Bool) : ℝ :=
  ∑ e ∈ g.edges D, g.coupling e *
    (FiniteSpin.sign (σ (g.left e)) * FiniteSpin.sign (σ (g.right e)))

/-- Current partition sums are the unnormalized spin Fourier coefficients,
divided by the number of configurations of the ambient graph. -/
theorem sum_exp_action_mul_character (D : Finset V) (p : Source V) :
    (∑ σ, Real.exp (g.action D σ) * spinCharacter p σ) =
      (2 : ℝ) ^ Fintype.card V * g.Z D p := by
  simpa only [FiniteSpin.numerator, FiniteSpin.boltzmann, FiniteSpin.edgeExponents,
    FiniteSpin.monomial_add, monomial_single, ZMod.natCast_zmod_val, action, spinCharacter] using!
    g.numerator_eq_Z D (fun x => (p x).val)

theorem Z_eq_of_action_eq (g' : Graph V E) (D : Finset V)
    (h : ∀ σ, g.action D σ = g'.action D σ) (p : Source V) :
    g.Z D p = g'.Z D p := by
  apply mul_left_cancel₀ (show (2 : ℝ) ^ Fintype.card V ≠ 0 by positivity)
  simp only [← sum_exp_action_mul_character, h]

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
