module

public import StressTensor.IsingIII.RadialSpin.Odd.Component.Entry
public import StressTensor.IsingIII.RadialSpin.Odd.Current.Main

/-! Conservation and coordinate parity for tensor entries. For the
ordinary spin-even multiplet, primarity follows from parity and energy
three. For a spin-odd current either reflection sign is allowed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {W : Tensor →ₗ[ℝ] Space μ} {ε : ℝ}

theorem conserved_of_primary (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ A, W A.transpose = W A) (ht : W 1 = 0)
    (hp : ∀ A, UniqueCFT.Radial.Primary hμ hcf.1 3 (W A))
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = ε • reflect hμ w (W A)) :
    Conserved hμ hcf.1 3 (entries W) :=
  ⟨entries_symm hs, fun i j => (hp (Matrix.single i j 1)).mode,
    divergence hμ hcf W hε hs ht hp hr⟩

theorem conserved_of_multiplet (hW : Multiplet hμ hcf.1 W) :
    Conserved hμ hcf.1 3 (entries W) :=
  conserved_of_primary hμ hcf (ε := 1) (.inl rfl) hW.symmetric hW.traceless
    (primary_of_multiplet hμ hcf hW) (fun w _ A => by rw [one_smul, hW.mirror])

theorem odd_current (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ A, W A.transpose = W A) (ht : W 1 = 0)
    (ho : ∀ A, spin hμ (W A) = -W A)
    (hp : ∀ A, UniqueCFT.Radial.Primary hμ hcf.1 3 (W A))
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = ε • reflect hμ w (W A)) :
    OddCurrent hμ hcf.1 ε (entries W) :=
  ⟨conserved_of_primary hμ hcf hε hs ht hp hr, hε,
    fun i j => ho (Matrix.single i j 1), entries_mirror hμ hε hr⟩

end StressTensor.IsingIII.RadialSpin.Odd
end
