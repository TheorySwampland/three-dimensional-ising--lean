module

public import UniqueCFT.Conformal.Kelvin.Plane
public import UniqueCFT.Conformal.Kelvin.Germ

/-! Inversion of the actual magnetic plane net, implemented on all
bounded open windows away from the pole by the same vacuum unitary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge Coupling Entropy.Planar

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ}

theorem net (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (D : Records μ) :
    ∃ u : Motion (Space globalGerm μ.toMeasure), u (vacuum globalGerm μ.toMeasure) =
      vacuum globalGerm μ.toMeasure ∧ ∀ E : Set ℂ, IsOpen E → Bornology.IsBounded E →
        0 ∉ closure E → D.openNet (Geometry.Kelvin.inv ⁻¹' E) = conjugate u (D.openNet E) := by
  obtain ⟨φ,hφ,ht,hg⟩ := germs hμ hcf
  exact net_of_germs hμ hφ ht hg D

end UniqueCFT.Kelvin
end
