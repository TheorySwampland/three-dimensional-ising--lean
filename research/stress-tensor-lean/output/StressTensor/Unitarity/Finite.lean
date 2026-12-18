module

public import StressTensor.Unitarity.Basic
public import UniqueCFT.Conformal.Radial.Level

/-! Primary modes are contained in a single nonzero eigenspace of
the compact radial contraction, including at energies outside the spectrum. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hcf : IsConformalField μ Δ) (d : ℝ)

theorem prim_le_level : prim hμ hs d ≤ level hs d := by
  intro x hx
  rw [level, Module.End.mem_eigenspace_iff]
  simpa using (prim_primary hμ hs d ⟨x,hx⟩).mode 1 zero_le_one

theorem prim_finite_of_scale : FiniteDimensional ℝ (prim hμ hs d) := by
  have := finite_level hμ hs d
  exact Submodule.finiteDimensional_of_le (prim_le_level hμ hs d)

theorem prim_finite : FiniteDimensional ℝ (prim hμ hcf.1 d) :=
  prim_finite_of_scale hμ hcf.1 d

end StressTensor.Unitarity
end
