module

public import UniqueCFT.Model.Selection
public import UniqueCFT.Selection.PotentialLoop

/-! Selection from two loop measurements. No absolute normalization of the
potential is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Selection
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest}
    {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}

/-- Agreement of the transferred loop readings on two quiet sequences
ending at the same state suffices for full convergence. -/
theorem full_limit_of_loops
    (hc : PotentialControl M T L e)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hf : FixedOn p (equalitySet (magneticOrbit ν p) M T))
    (hl : LocalRigidity (magneticOrbit ν p) (equalitySet (magneticOrbit ν p) M T))
    (hv : LoopComparison (magneticOrbit ν p) M T L) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ ∧
      lawProfile μ ∈ equalitySet (magneticOrbit ν p) M T :=
  full_limit_of_endpoint_difference hc hb hf hl hv.difference

end UniqueCFT
end
