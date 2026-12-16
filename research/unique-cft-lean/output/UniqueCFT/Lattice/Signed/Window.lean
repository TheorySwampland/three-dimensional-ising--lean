module

public import UniqueCFT.Lattice.Signed.Statement
public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-!
# Positive magnetic windows for odd readings

Take the odd part of an exponential of a nonnegative test. The support
bounds are in physical units and the length parameter n corresponds to
the mesh 1/n.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open QFTModel.Ising3D

def sinhReading (ν : CriticalState) (p : NormalizationTest) (n : ℕ)
    (f : RealTest) (σ : SpinConfiguration) : ℝ :=
  Real.sinh (normalizedMagnetization ν p ((n:ℝ)⁻¹) σ f)

def WindowTest (l r : ℝ) (f : RealTest) : Prop :=
  HasCompactSupport ⇑f ∧ (∀ x, 0 ≤ f x) ∧ tsupport ⇑f ⊆ {x | l < ‖x‖ ∧ ‖x‖ < r}

end UniqueCFT.Mixing
end
