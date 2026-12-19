module

public import QFTModel.Ising3D.StatisticalMechanics.Transfer.Definition
import StressTensor.IsingIII.Conservation.Main

/-! # Rigidity for the statistical mechanics transfer operator -/

@[expose] public section
namespace QFTModel.Ising3D.StatisticalMechanics.Transfer

/-- Every finite-range eigenoperator of the periodic slice transfer
is scalar. A nonzero scalar can only have eigenvalue one. -/
theorem finite_transfer_rigidity {N r : ℕ} [NeZero N] {β h : ℝ} {q : ℂ} {Q : Op (Site N)}
    (hN : 4 * (r + 3) < N) (hβ : β ≠ 0) (hh : h ≠ 0) (hq : q ≠ 0)
    (hQ : LocalSum r Q) (hu : U β h * Q = q • (Q * U β h)) :
    (∃ c : ℂ, Q = c • 1) ∧ (q ≠ 1 → Q = 0) :=
  StressTensor.IsingIII.Conservation.rigidity hN hβ hh hq hQ hu

end QFTModel.Ising3D.StatisticalMechanics.Transfer
