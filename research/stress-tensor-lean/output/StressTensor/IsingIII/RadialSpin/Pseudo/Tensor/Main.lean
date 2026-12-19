module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Basic
public import StressTensor.IsingIII.RadialSpin.Pseudo.Tensor.Basic

/-! The first diagonal entry lies in the wide double-mirror space.
Its third reflection has sign minus, so third-mirror invariance at
energy three annihilates the full pseudotensor. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Pseudo.Multiplet

open Matrix UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {W : Tensor →ₗ[ℝ] Space μ}

theorem wide (hW : Multiplet hμ hs W) : Wide hμ (W (vecMulVec (axis 0) (axis 0))) :=
  ⟨hW.even _, hW.axis_odd 0, hW.axis_odd 1⟩

theorem zero_of_third (hW : Multiplet hμ hs W)
    (hfix : ∀ x : Space μ, Wide hμ x → Mode hs 3 x → reflect hμ (axis 2) x = x) :
    W = 0 := by
  apply hW.zero_of_axis
  have he : (2 : ℝ) • W (vecMulVec (axis 0) (axis 0)) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp ((hfix _ hW.wide (hW.mode _)).symm.trans (hW.axis_odd 2))
  exact (smul_eq_zero.mp he).resolve_left two_ne_zero

end StressTensor.IsingIII.RadialSpin.Pseudo.Multiplet
